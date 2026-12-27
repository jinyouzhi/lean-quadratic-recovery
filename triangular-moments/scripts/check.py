#!/usr/bin/env python3
"""Rebuild the project and examples in a new local directory, then check axioms."""
import argparse
import concurrent.futures as futures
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
ENTRY = "TriangleMoments"
LEAN_VERSION = "4.36.0"
LEAN_REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def capture(*args):
    return subprocess.check_output(args, text=True).strip()


def source_graph():
    files = [Path(ENTRY + ".lean"), *sorted(Path(ENTRY).rglob("*.lean"))]
    modules = {".".join(p.with_suffix("").parts): p for p in files}
    edges = {}
    for name, path in modules.items():
        src = path.read_text(encoding="utf8")
        deps = set(re.findall(r"^import\s+([\w.]+)\s*$", src, re.M))
        outside = deps - modules.keys() - {"Mathlib"}
        require(deps and not outside, f"{path} has unexpected imports {outside}")
        edges[name] = sorted(deps - {"Mathlib"})
    reachable = set()

    def visit(name):
        if name not in reachable:
            reachable.add(name)
            for dep in edges[name]:
                visit(dep)

    visit(ENTRY)
    require(set(modules) == reachable, f"Unreachable files {set(modules) - reachable}")
    return {path: [modules[parent] for parent in edges[name]] for name, path in modules.items()}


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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", action="store_true", help="compare with the shipped verification")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1, help="concurrent Lean processes")
    args = parser.parse_args()
    compare = args.compare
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
    for name, rev in pins.items():
        require(capture("git", "-C", f".lake/packages/{name}", "rev-parse", "HEAD") == rev,
                f"Unexpected checked-out revision for {name}")
    print(version, "\nMathlib", MATHLIB, flush=True)
    graph = source_graph()
    modules = list(graph)
    tests = [Path("tests/Examples.lean"), Path("tests/Audit.lean")]
    inputs = modules + tests + list(map(Path, ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]))
    examples = len(re.findall(r"^example\s", tests[0].read_text(), re.M))
    require(examples > 0, "Could not find any Lean examples")
    digest = fingerprint(inputs)
    if compare:
        reference = json.loads(Path("docs/verification.json").read_text())
        require(reference["build_inputs_sha256"] == digest, "Proof inputs differ from the archive")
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

    def compile_file(src):
        target = out / src.with_suffix(".olean")
        target.parent.mkdir(exist_ok=True, parents=True)
        cmd = ["lean", "-j2", "-M12500", "--tstack=1048576", "-DautoImplicit=false",
               "-DrelaxedAutoImplicit=false", "-DwarningAsError=true", "-o", str(target), str(src)]
        p = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        target.with_suffix(".log").write_text(p.stdout, encoding="utf8")
        if p.returncode or re.search(r"(warning|error)(?:\([^)]*\))?:", p.stdout):
            print(p.stdout, file=sys.stderr)
            raise SystemExit(p.returncode or 1)
        return p.stdout

    graph.update({test: [Path(ENTRY + ".lean")] for test in tests})
    sorter = graphlib.TopologicalSorter(graph)
    sorter.prepare()
    running = {}
    finished = 0
    total = None
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while sorter.is_active():
            for src in sorter.get_ready():
                running[pool.submit(compile_file, src)] = src
            done, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
            for job in done:
                src = running.pop(job)
                finished += 1
                print(f"{finished:03}/{len(graph)} {src}", flush=True)
                try:
                    text = job.result()
                except BaseException:
                    for pending in running:
                        pending.cancel()
                    raise
                if src == tests[-1]:
                    total = audit(text)
                sorter.done(src)
    require(total and finished == len(graph), "The check did not finish")
    require(set(source_graph()) == set(modules), "Project module set changed during compilation")
    require(digest == fingerprint(inputs), "A project file changed during the check")
    stats = dict(lean_commit=LEAN_REV, mathlib=MATHLIB, build_inputs_sha256=digest,
                 modules=len(modules), test_files=len(tests), examples=examples, axiom_reports=total,
                 allowed_axioms=sorted(ALLOWED), wall_seconds=round(time.monotonic()-start, 2),
                 maxrss_linux_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    report = json.dumps(stats, indent=2) + "\n"
    (out / "result.json").write_text(report, encoding="utf8")
    print(report, end="")
    if compare:
        for key in stats.keys() - {"wall_seconds", "maxrss_linux_kib"}:
            require(reference[key] == stats[key], f"Different result for {key}")
        require((out / "tests/Audit.log").read_bytes() == Path("docs/axioms.txt").read_bytes(),
                "Axiom report differs from the archive")
        print("Verified proof inputs, examples, axiom reports and revisions against docs/.")


if __name__ == "__main__":
    main()
