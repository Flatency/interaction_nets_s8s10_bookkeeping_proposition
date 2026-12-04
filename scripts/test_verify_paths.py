#!/usr/bin/env python3
"""Integration regression for caller-relative paths; executes the real Lean audit."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain-bin", type=Path)
    args = parser.parse_args()
    bindir = args.toolchain_bin.resolve() if args.toolchain_bin else None
    default = (ROOT / "scripts/axioms.json").resolve()
    entries = [{"module": "S8S10.PrefixCostCertificate",
                "declaration": "S8S10.PrefixCost.Certificate.ExternalMissingTheorem"}]
    with tempfile.TemporaryDirectory(prefix="s8s10-manifest-paths-") as tmp:
        external = Path(tmp).resolve()
        collision = external / "scripts/axioms.json"
        collision.parent.mkdir()
        collision.write_text(json.dumps(entries))
        cases = [
            ("default", [], default, 0),
            ("external-relative", ["--manifest", "scripts/axioms.json"], collision, 1),
            ("external-absolute", ["--manifest", str(collision)], collision, 1),
            ("repository-absolute", ["--manifest", str(default)], default, 0),
        ]
        for label, options, manifest, expected in cases:
            command = [sys.executable, str(ROOT / "scripts/verify.py"), "audit", *options]
            if bindir:
                # Exercise the other caller-relative CLI path in the same run.
                command += ["--toolchain-bin", os.path.relpath(bindir, external)]
            completed = subprocess.run(command, cwd=external, text=True,
                                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            assert completed.returncode == expected, (label, completed.stdout)
            evidence = [line.removeprefix("Evidence: ") for line in completed.stdout.splitlines()
                        if line.startswith("Evidence: ")]
            assert len(evidence) == 1, completed.stdout
            report_path = Path(evidence[0])
            report = json.loads(report_path.read_text())
            assert report["manifest_path"] == str(manifest), report
            assert report["audit_entries"] == json.loads(manifest.read_text()), report
            assert report["status"] == ("passed" if expected == 0 else "failed"), report
            assert report["full_library_passed"] is False, report
            if expected:
                log = (report_path.parent / "commands.log").read_text()
                assert "Unknown constant `S8S10.PrefixCost.Certificate.ExternalMissingTheorem`" in log, log
            print(f"PASS {label}: exit={completed.returncode}; manifest={manifest}; evidence={report_path}", flush=True)


if __name__ == "__main__":
    main()
