#!/usr/bin/env python3
"""Check the exact-source D0 standalone profile; never certify the old aggregate."""
import argparse, hashlib, json, os, re, subprocess, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REMAP = {"S8S10." + n: "S8S10." + n + "Core" for n in (
    "PropagatedSocket", "CopiedSubtreeWires", "SocketCausality",
    "ProducerBindingTransport", "SourceReportSchedules", "SourceTableSemantics",
    "PositiveReportSupport", "DescendantWindowSpec")}
REMAP.update({"S8S10.LexicalSubterm": "S8S10.LexicalSubtermCore",
              "S8S10.VariablePortReference": "S8S10.VariablePortCopyCore"})

REMAP.update({"S8S10." + n: "S8S10.BodyReturnSourceCore" for n in
              ("SourceSocketPins", "BodyReturnPorts", "BodyReturnDomain")})

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--toolchain-bin", required=True, type=Path)
    ap.add_argument("--output", required=True, type=Path, help="new, isolated output directory")
    ap.add_argument("--cache", action="append", default=[], help="source-root:compiled-lib (read only)")
    ap.add_argument("--package-lib", action="append", default=[], type=Path)
    ap.add_argument("--target", default="S8S10.NativeCommD0Lift")
    ap.add_argument("--timeout", type=int, default=90)
    ap.add_argument("--prepare-only", action="store_true")
    args = ap.parse_args()
    assert re.fullmatch(r"S8S10\.[A-Za-z0-9_]+", args.target), args.target
    out = args.output.resolve(); out.mkdir(parents=True, exist_ok=True)
    srcroot = out / "source"; lib = out / "lib"; lib.mkdir(exist_ok=True)
    lean = args.toolchain_bin.resolve() / "lean"
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    expected = (ROOT / "lean-toolchain").read_text().strip().removeprefix("leanprover/lean4:v")
    assert version.startswith("Lean (version " + expected + ","), version
    caches = [tuple(Path(p).resolve() for p in c.split(":", 1)) for c in args.cache]
    projections = json.loads((ROOT / "profiles/d0/declarations.json").read_text())
    texts = {}; provenance = {}
    for m, spec in projections.items():
        p = ROOT / (m.replace(".", "/") + ".lean")
        data = p.read_bytes(); assert sha(data) == spec["source_sha256"], (m, "source drift")
        lines = data.decode().splitlines(keepends=True); chunks = []
        for part in spec["parts"]:
            if "scaffold" in part:
                s = part["scaffold"]
                assert not s.strip() or re.match(r"^(import|namespace|end|open|set_option)\b", s)
            else:
                s = "".join(lines[part["start"]-1:part["end"]])
                assert sha(s.encode()) == part["sha256"], (m, part)
            chunks.append(s)
        texts[m] = "".join(chunks)
    deps = {}; order = []; visiting = set(); seen = set()
    def visit(m):
        m = REMAP.get(m, m)
        if not m.startswith("S8S10.") or m in seen: return
        assert m not in visiting, (m, "cycle")
        visiting.add(m)
        path = Path(m.replace(".", "/") + ".lean")
        raw = texts.get(m, (ROOT / path).read_text())
        text = re.sub(r"^import (\S+)", lambda x: "import " + REMAP.get(x[1], x[1]), raw, flags=re.M)
        texts[m] = text
        provenance[m] = {"source_sha256": sha((ROOT/path).read_bytes()),
                         "generated_sha256": sha(text.encode()), "projected": m in projections,
                         "imports_remapped": text != raw}
        deps[m] = re.findall(r"^import (S8S10\.\S+)", text, re.M)
        for d in deps[m]: visit(d)
        visiting.remove(m); seen.add(m); order.append(m)
    visit(args.target)
    fresh = set(); entries = []; source_compatible = {}; context_hash = {}
    def compatible(base, m):
        key = (str(base), m)
        if key in source_compatible: return source_compatible[key]
        p = base / (m.replace(".", "/") + ".lean")
        ok = p.exists() and p.read_text() == texts[m] and all(compatible(base, d) for d in deps[m])
        source_compatible[key] = ok
        return ok
    for m in order:
        path = Path(m.replace(".", "/") + ".lean")
        artifact = None
        for base, cache in caches:
            p = base/path; a = cache/path.with_suffix(".olean")
            if compatible(base, m) and a.exists():
                artifact = a; break
        if m == args.target: artifact = None  # Recheck the requested source itself.
        dst = srcroot/path; dst.parent.mkdir(parents=True, exist_ok=True)
        assert not dst.is_symlink(); dst.write_text(texts[m])
        target = lib/path.with_suffix(".olean"); target.parent.mkdir(parents=True, exist_ok=True)
        if artifact:
            for suffix in (".olean", ".olean.server", ".olean.private", ".ilean"):
                a = artifact.with_suffix(suffix); b = target.with_suffix(suffix)
                if a.exists():
                    if b.exists() or b.is_symlink(): assert b.is_symlink() and b.resolve() == a.resolve()
                    else: b.symlink_to(a)
        else:
            fresh.add(m); assert not target.is_symlink()
        context_hash[m] = sha((version + texts[m] + "".join(context_hash[d] for d in deps[m])).encode())
        entries.append({"module": m, **provenance[m], "cached_artifact": str(artifact) if artifact else None})
    plan = {"source_root": str(ROOT), "generated_source": str(srcroot), "lib": str(lib),
            "target": args.target, "closure_size": len(order), "fresh_count": len(fresh),
            "entries": entries, "compile_order": [m for m in order if m in fresh]}
    (out/"plan.json").write_text(json.dumps(plan, indent=2)+"\n")
    print("closure",len(order),"fresh",len(fresh),flush=True)
    if args.prepare_only: return
    env = os.environ.copy()
    for k in ("LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE", "LEAN"): env.pop(k, None)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [lib, *args.package_lib]))
    env["LEAN_NUM_THREADS"] = "1"
    result_path = out/"result.json"
    old = json.loads(result_path.read_text()) if result_path.exists() else {}
    prior = {x["module"]: x for x in old.get("modules", [])}
    report = {"scope": "exact-source D0 standalone profile", "status": "running", "lean_version": version,
              "full_library_passed": False, "aggregate_compatibility_checked": False,
              "source_commit": subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip(),
              "modules": [], "axioms": []}
    def save(): result_path.write_text(json.dumps(report, indent=2)+"\n")
    save()
    for m in order:
        if m not in fresh: continue
        path = Path(m.replace(".", "/")+".lean"); target = lib/path.with_suffix(".olean")
        digest = context_hash[m]; previous = prior.get(m, {})
        if previous.get("status") == "passed" and previous.get("source_sha256") == digest and target.exists():
            report["modules"].append(previous); save(); continue
        assert not target.is_symlink()
        cmd = [str(lean), "-DwarningAsError=true", "-o", str(target), "-i", str(target.with_suffix(".ilean")), str(path)]
        entry = {"module": m, "source_sha256": digest, "command": cmd, "status": "running"}
        report["modules"].append(entry); save(); print("BUILD",m,flush=True); start = time.monotonic()
        with (out/(m+".log")).open("w") as log:
            try: p = subprocess.run(cmd,cwd=srcroot,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=args.timeout)
            except subprocess.TimeoutExpired:
                entry.update(status="timeout", seconds=time.monotonic()-start); report["status"]="failed";save();return 1
        entry.update(status="passed" if p.returncode==0 else "failed",exit_code=p.returncode,seconds=time.monotonic()-start);save()
        if p.returncode:
            print((out/(m+".log")).read_text());report["status"]="failed";save();return 1
    audit = json.loads((ROOT/"profiles/d0/axioms.json").read_text())
    audit = [x for x in audit if x["module"] in seen]
    text = "import Lean\n"+"".join("import "+m+"\n" for m in dict.fromkeys(x["module"] for x in audit))
    for x in audit:
        name=x["declaration"]
        assert re.fullmatch(r"[A-Za-z0-9_.]+",name)
        text += f'''\n#print axioms {name}
run_cmd do
  let axioms ← Lean.collectAxioms ``{name}
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom: {{ax}}"
'''
    harness=srcroot/"Audit.lean";harness.write_text(text)
    p=subprocess.run([str(lean),"-DwarningAsError=true",str(harness)],cwd=srcroot,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=args.timeout)
    (out/"axioms.log").write_text(p.stdout);report["axioms"]=audit;report["audit_exit_code"]=p.returncode
    report["status"]="passed" if p.returncode==0 else "failed";save()
    print("audit entries",len(audit),"status",report["status"],flush=True)
    if p.returncode:print(p.stdout)
    return p.returncode
if __name__ == "__main__": raise SystemExit(main())
