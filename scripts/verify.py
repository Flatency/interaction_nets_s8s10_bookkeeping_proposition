#!/usr/bin/env python3
"""Repeatable, scoped Lean checks; see scripts/verification.md."""
import argparse
import datetime
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*\Z")


def positive(value):
    n = int(value)
    if n <= 0:
        raise argparse.ArgumentTypeError("must be positive")
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=["modules", "full", "audit"])
    parser.add_argument("modules", nargs="*", help="Lean module names (modules scope only)")
    parser.add_argument("--toolchain-bin", type=Path, help="bin directory of the pinned Lean release; otherwise use elan")
    parser.add_argument("--manifest", type=Path, default=ROOT / "scripts/axioms.json")
    parser.add_argument("--timeout", type=positive, default=1800, help="seconds per command (default: 1800)")
    parser.add_argument("--threads", type=positive, default=1, help="LEAN_NUM_THREADS per process; not a Lake job limit")
    args = parser.parse_args()
    if (args.scope == "modules") != bool(args.modules):
        parser.error("modules scope requires module names; full/audit accept no module names")
    # CLI paths belong to the caller, before switching to the project directory.
    args.manifest = args.manifest.resolve()
    if args.toolchain_bin:
        args.toolchain_bin = args.toolchain_bin.resolve()
    os.chdir(ROOT)
    out = ROOT / ".lake/verification"
    out.mkdir(parents=True, exist_ok=True)
    run_dir = Path(tempfile.mkdtemp(prefix=datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ-"), dir=out))
    report = {"scope": args.scope, "status": "running", "full_library_passed": False,
              "commands": [], "threads": args.threads, "timeout_seconds_per_command": args.timeout}
    report_path = run_dir / "result.json"
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = str(args.threads)
    # Do not let an ambient Lean installation change imports or tool selection.
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE", "LEAN"):
        env.pop(key, None)

    def save():
        report_path.write_text(json.dumps(report, indent=2) + "\n")

    def run(command):
        record = {"argv": list(map(str, command)), "status": "running"}
        report["commands"].append(record)
        save()
        print("+ " + shlex.join(record["argv"]), flush=True)
        start = time.monotonic()
        with (run_dir / "commands.log").open("a") as log:
            log.write("\n+ " + shlex.join(record["argv"]) + "\n")
            log.flush()
            proc = subprocess.Popen(record["argv"], stdout=log, stderr=subprocess.STDOUT,
                                    env=env, start_new_session=True)
            try:
                code = proc.wait(timeout=args.timeout)
            except (subprocess.TimeoutExpired, KeyboardInterrupt):
                # Lake may have spawned Lean children. Stop the whole group.
                try:
                    os.killpg(proc.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    pass
                finally:
                    # The Lake parent can exit before a child; clean the group too.
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    proc.wait()
                record["status"] = "interrupted"
                raise
            finally:
                record["seconds"] = round(time.monotonic() - start, 3)
                record["exit_code"] = proc.returncode
                save()
        record["status"] = "passed" if code == 0 else "failed"
        save()
        if code:
            raise RuntimeError(f"command exited {code}; see commands.log")

    def interrupt(signum, frame):
        raise KeyboardInterrupt

    signal.signal(signal.SIGTERM, interrupt)
    save()
    print(f"Scope: {args.scope}; evidence: {run_dir}", flush=True)
    code = 1
    try:
        report["commit"] = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
        report["worktree_status"] = subprocess.check_output(["git", "status", "--porcelain"], text=True)
        pinned = (ROOT / "lean-toolchain").read_text().strip()
        report["toolchain"] = pinned
        if args.toolchain_bin:
            bindir = args.toolchain_bin.resolve()
            env["PATH"] = str(bindir) + os.pathsep + env.get("PATH", "")
            lake, lean = [str(bindir / "lake")], [str(bindir / "lean")]
        else:
            elan = shutil.which("elan")
            if not elan:
                raise RuntimeError("elan not found; install the pinned toolchain or pass --toolchain-bin")
            lake, lean = [elan, "run", pinned, "lake"], [elan, "run", pinned, "lean"]
        version = subprocess.check_output(lean + ["--version"], env=env, text=True, timeout=args.timeout).strip()
        report["lean_version"] = version
        expected = pinned.removeprefix("leanprover/lean4:v")
        if not version.startswith(f"Lean (version {expected},"):
            raise RuntimeError(f"toolchain mismatch: expected {pinned}, got {version}")
        run(lake + ["--version"])
        audit = []
        modules = args.modules
        if args.scope == "audit":
            report["manifest_path"] = str(args.manifest)
            save()
            print(f"Audit manifest: {args.manifest}", flush=True)
            audit = json.loads(args.manifest.read_text())
            if not isinstance(audit, list) or not audit:
                raise RuntimeError("audit manifest must be a nonempty list")
            for item in audit:
                if not isinstance(item, dict) or set(item) != {"module", "declaration"} or not all(isinstance(v, str) and NAME.fullmatch(v) for v in item.values()):
                    raise RuntimeError("invalid audit entry: expected module and declaration names")
            modules = list(dict.fromkeys(item["module"] for item in audit))
            report["audit_entries"] = audit
        for module in modules:
            if not NAME.fullmatch(module) or not (ROOT / (module.replace(".", "/") + ".lean")).is_file():
                raise RuntimeError(f"unknown local module: {module}")
        report["modules"] = modules
        # One requested module per invocation retains Lake's normal incremental cache.
        targets = [["+" + module] for module in modules] if args.scope != "full" else [["S8S10"]]
        for target in targets:
            run(lake + ["--wfail", "build"] + target)
        if args.scope == "audit":
            source = "import Lean\n" + "".join(f"import {m}\n" for m in modules)
            for item in audit:
                name = item["declaration"]
                source += f'''\n#print axioms {name}
run_cmd do
  let name := ``{name}
  let axioms ← Lean.collectAxioms name
  if axioms.contains ``sorryAx then
    throwError "sorryAx dependency: {name}"
'''
            harness = run_dir / "Audit.lean"
            harness.write_text(source)
            run(lake + ["env", "lean", "-DwarningAsError=true", str(harness)])
        report["status"] = "passed"
        report["full_library_passed"] = args.scope == "full"
        code = 0
    except subprocess.TimeoutExpired:
        report["status"] = "timeout"
        report["error"] = "command time limit exceeded; completed cache artifacts retained"
        code = 124
    except KeyboardInterrupt:
        report["status"] = "interrupted"
        code = 130
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        report["status"] = "failed"
        report["error"] = str(error)
    finally:
        save()
        print(f"{args.scope}: {report['status']}; full_library_passed={report['full_library_passed']}")
        print(f"Evidence: {report_path}")
    return code


if __name__ == "__main__":
    sys.exit(main())
