#!/usr/bin/env python3
"""Rebuild the project and examples in a new local directory, then check axioms."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
ENTRY = "OW04Recovery"
LEAN_VERSION = "4.36.0"
LEAN_REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def capture(*args):
    return subprocess.check_output(args, text=True).strip()


def sources():
    files = [*sorted(Path().glob("*.lean")), *sorted(Path("LocalTable").glob("*.lean"))]
    upstream = json.loads(Path("docs/upstream.json").read_text())
    vendor = sorted(Path("Conjectures").rglob("*.lean"))
    actual = {".".join(p.with_suffix("").parts): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in vendor}
    require(actual == upstream and len(vendor) == 45, "Community module hash mismatch")
    require(not any(k.endswith((".Ow04", ".OWFinal", ".Winners")) for k in actual),
            "Unexpected OW04 final module")
    files.extend(vendor)
    problem = Path("target.txt").read_bytes()
    require(hashlib.sha256(problem).hexdigest() ==
            "4fe0c2e24ba2914020a9edb8d2a502769403734c594dfdf2e14087df122f024a",
            "Wrong target.txt")
    require(b"theorem OW04Local.frozen : (" + problem + b") := by" in Path("Frozen.lean").read_bytes(),
            "The Lean statement differs from the original target")
    modules = {".".join(p.with_suffix("").parts): p for p in files}
    edges = {}
    for name, path in modules.items():
        src = path.read_text(encoding="utf8")
        deps = set(re.findall(r"^(?:(?:public|private) )?import\s+([\w.]+)\s*$", src, re.M))
        outside = {m for m in deps - modules.keys() if m != "Mathlib" and not m.startswith("Mathlib.")}
        require(deps and not outside, f"{path} has unexpected imports {outside}")
        edges[name] = sorted(deps & modules.keys())
    reachable = set()

    def visit(name):
        if name not in reachable:
            reachable.add(name)
            for dep in edges[name]:
                visit(dep)

    visit(ENTRY)
    require(set(modules) == reachable, f"Unreachable files {set(modules) - reachable}")
    return modules, edges


def audit(text):
    tests = Path("tests/Audit.lean").read_text(encoding="utf8")
    names = re.findall(r"^#print axioms (\S+)$", tests, re.M)
    actual = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", text)
    require(len(names) >= 1 and [name for name, _ in actual] == names,
            "One or more axiom reports missing or malformed")
    for name, words in actual:
        axioms = {s.strip() for s in words.split(",")}
        require(axioms <= ALLOWED, f"{name} used unexpected axioms {axioms - ALLOWED}")
    return len(actual)


def fingerprint(files):
    h = hashlib.sha256()
    for path in sorted(files):
        h.update(str(path).encode("utf8") + b"\0" + hashlib.sha256(path.read_bytes()).digest())
    return h.hexdigest()


def main():
    os.chdir(ROOT)
    os.umask(0o077)
    start = time.monotonic()
    manifest = json.loads(Path("lake-manifest.json").read_text())
    pins = {m["name"]: m["rev"] for m in manifest["packages"]}
    require(pins["mathlib"] == MATHLIB, "Unexpected Mathlib revision in manifest")
    # Query Lake once. The build never invokes lake update.
    raw = capture("lake", "env", "printenv", "LEAN_PATH")
    version = capture("lean", "--version")
    require(LEAN_VERSION in version and LEAN_REV in version, version)
    require(capture("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD") == MATHLIB,
            "Unexpected checked-out Mathlib revision")
    print(version, "\nMathlib", MATHLIB, flush=True)
    modules, edges = sources()
    tests = [Path("tests/Audit.lean")]
    inputs = list(modules.values()) + tests + list(map(Path, ["target.txt", "docs/upstream.json", "lean-toolchain", "lakefile.toml", "lake-manifest.json"]))
    digest = fingerprint(inputs)
    work = ROOT / ".build"
    work.mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="check-", dir=work))
    print("Logs and local artifacts", out.relative_to(ROOT), flush=True)
    # Keep only the requested toolchain and the packages in the manifest.
    permitted = {(ROOT / ".lake/packages" / m / ".lake/build/lib/lean").resolve() for m in pins}
    permitted.add((Path(capture("lean", "--print-prefix")) / "lib/lean").resolve())
    deps = [str(Path(p).resolve()) for p in raw.split(os.pathsep)
            if p and Path(p).resolve() in permitted]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *deps]), LEAN_NUM_THREADS="2")
    def compile_one(src):
        vendor = src.parts[0] == "Conjectures"
        target = out / src.with_suffix(".olean")
        target.parent.mkdir(exist_ok=True, parents=True)
        cmd = ["lean", "-j2", "-M12500", "--tstack=1048576"]
        if not vendor:
            cmd += ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
        cmd += ["-o", str(target), str(src)]
        p = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        target.with_suffix(".log").write_text(p.stdout, encoding="utf8")
        if p.returncode or (not vendor and re.search(r"(warning|error)(?:\([^)]*\))?:", p.stdout)):
            print(p.stdout, file=sys.stderr)
            raise SystemExit(p.returncode or 1)
        return p.stdout

    sorter = graphlib.TopologicalSorter(edges)
    sorter.prepare()
    pending = {}
    workers = int(os.environ.get("OW_JOBS", "2"))
    require(1 <= workers <= 4, "Use OW_JOBS=1, 2, 3 or 4")
    i = 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while sorter.is_active():
            for m in sorter.get_ready():
                pending[pool.submit(compile_one, modules[m])] = m
            finished, _ = wait(pending, return_when=FIRST_COMPLETED)
            for f in finished:
                f.result()
                m = pending.pop(f)
                sorter.done(m)
                i += 1
                print(f"{i:02}/{len(modules)} {modules[m]}", flush=True)
    total = audit(compile_one(tests[-1]))
    require(digest == fingerprint(inputs), "A project file changed during the check")
    stats = dict(lean_commit=LEAN_REV, mathlib=MATHLIB, build_inputs_sha256=digest,
                 modules=len(modules), vendor=45, test_files=len(tests), axiom_reports=total,
                 allowed_axioms=sorted(ALLOWED), wall_seconds=round(time.monotonic()-start, 2),
                 maxrss_linux_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    report = json.dumps(stats, indent=2) + "\n"
    (out / "result.json").write_text(report, encoding="utf8")
    print(report, end="")


if __name__ == "__main__":
    main()
