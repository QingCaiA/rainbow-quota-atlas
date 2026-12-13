"""Rebuild into an empty directory, audit all declarations and replay the kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import tempfile

os.chdir(Path(__file__).resolve().parent)
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--packages", type=Path, default=Path(".lake/packages"),
                 help="directory containing the nine pinned Lake packages")
cli.add_argument("--record", action="store_true", help="write verification/check.txt on success")
cli.add_argument("--await-final", type=Path, help="wait after compiling the fixed dependency closure until a local signal file exists")
args = cli.parse_args()
env = dict(os.environ, LEAN_NUM_THREADS="1", GIT_OPTIONAL_LOCKS="0")
log = []


def note(line):
    log.append(line)
    print(line, flush=True)


def run(cmd, cwd=None):
    res = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    text = res.stdout.rstrip()
    if text:
        note(text)
    if res.returncode or any(w in text for w in ("PANIC", "uncaught exception", "error:", "warning:")):
        raise SystemExit("Command failed: " + " ".join(map(str, cmd)))
    return text


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    fixed = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "Replay.lean",
             "Audit.lean", "Rainbow.lean", "verify.py"]
    paths = [Path(s) for s in fixed] + sorted(Path("Rainbow").glob("*.lean"))
    return {p.as_posix(): sha(p) for p in paths}


def proof_files():
    return {p.stem if p.parent == Path(".") else "Rainbow." + p.stem: p
            for p in [Path("Rainbow.lean"), *sorted(Path("Rainbow").glob("*.lean"))]}


def order(files, prefix=False):
    seen, done = set(), []

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        src = files[name].read_text(encoding="utf-8")
        if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|"
                     r"ofReduceBool|ofReduceNat|implemented_by|extern|run_tac|run_cmd|"
                     r"proof_wanted|implementedBy|trustCompiler|debug_skipKernelTC)\b", src):
            raise SystemExit("Unexpected construct in " + name)
        for dep in re.findall(r"^import (Rainbow\.\w+)", src, re.M):
            visit(dep)
        done.append(name)

    visit("Rainbow.Joint")
    if prefix:
        return done
    visit("Rainbow")
    if seen != set(files):
        raise SystemExit("Unreachable sources: " + str(set(files) - seen))
    return done


def public(files):
    # Public, explicitly named theorem and lemma commands, in source order.
    for path in files.values():
        scope = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("namespace "):
                scope.append(line.split()[1])
            elif line.startswith("end ") and scope:
                scope.pop()
            decl = re.match(r"^(?:@\[simp\] )?(?:theorem|lemma) (\S+)", line)
            if decl:
                yield ".".join([*scope, decl[1]])


note("$ lean --version")
version = run(["lean", "--version"])
if "version 4.19.0," not in version or "6caaee842e94" not in version:
    raise SystemExit("Use the pinned Lean release")
paths = []
note("Checking git rev-parse HEAD and git status --porcelain --untracked-files=no")
for pkg in json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
    folder = (args.packages / pkg["name"]).resolve()
    note(pkg["name"])
    if run(["git", "rev-parse", "HEAD"], folder) != pkg["rev"]:
        raise SystemExit("Dependency revision mismatch")
    if run(["git", "status", "--porcelain", "--untracked-files=no"], folder):
        raise SystemExit("Modified dependency")
    paths.append(folder / ".lake/build/lib/lean")
opts = ["lean", "-j1", "-DwarningAsError=true"]
with tempfile.TemporaryDirectory(prefix="rb-") as tmp:
    env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp, *paths]))
    note("LEAN_PATH consists of a fresh build directory and the package build paths.")
    def compile_one(name):
        src = files[name]
        out = src.with_suffix(".olean")
        (tmp / out).parent.mkdir(exist_ok=True)
        note("$ " + " ".join(opts) + " -o $BUILD/" + out.as_posix() + " " + src.as_posix())
        run([*opts, "-o", tmp / out, src])
    # Nothing is reused from previous invocations. Both stages run in this
    # process, in one temporary directory that was empty at startup.
    files = proof_files()
    prefix = order(files, prefix=True)
    frozen = [files[n] for n in prefix] + [Path(n) for n in ("lean-toolchain","lakefile.toml","lake-manifest.json","verify.py","Replay.lean")]
    fixed = {p: sha(p) for p in frozen}
    for n in prefix:
        compile_one(n)
    if args.await_final:
        while not args.await_final.exists():
            time.sleep(5)
    initial = inputs()
    files = proof_files()
    modules = order(files)
    theorems = list(public(files))
    audit = Path("Audit.lean").read_text(encoding="utf-8")
    if not theorems or sorted(theorems) != sorted(re.findall(r"^#print axioms (\S+)", audit, re.M)):
        raise SystemExit("Audit.lean does not cover the current theorem list")
    note("Source checks passed for %d modules and %d named public theorems and lemmas."
         % (len(modules), len(theorems)))
    if modules[:len(prefix)] != prefix or any(initial[p.as_posix()] != d for p,d in fixed.items()):
        raise SystemExit("Fixed dependency changed")
    note("PASS stable dependency prefix (%d modules)" % len(prefix))
    for name in modules[len(prefix):]:
        compile_one(name)
    note("PASS fresh compilation")
    note("$ " + " ".join(opts) + " Audit.lean")
    text = run([*opts, "Audit.lean"])
    if text.count("MAIN BEGIN") != 1 or text.count("MAIN END") != 1:
        raise SystemExit("Missing statements")
    check = re.search(r"PASS transitive axiom audit for (\d+) declarations", text)
    if not check or any("'" + t + "'" not in text for t in theorems):
        raise SystemExit("Incomplete audit")
    note("$ " + " ".join(opts) + " --run Replay.lean")
    replay = run([*opts, "--run", "Replay.lean"])
    if (f"PASS kernel replay, {len(modules)} modules, {check[1]} declarations," not in replay
            or any("\n" + name + "  " not in "\n" + replay for name in modules)):
        raise SystemExit("Incomplete replay")
if initial != inputs():
    raise SystemExit("Inputs changed during verification")
note("SHA-256 of verification inputs")
for path, digest in initial.items():
    note(f"{digest}  {path}")
note("PASS all checks")
if args.record:
    target = Path("verification/check.txt")
    target.parent.mkdir(exist_ok=True)
    target.write_bytes(("\n".join(log) + "\n").encode("utf-8"))
    items = text.split("MAIN BEGIN",1)[1].split("MAIN END",1)[0].strip()
    Path("verification/statements.txt").write_bytes((items+"\n").encode("utf-8"))
