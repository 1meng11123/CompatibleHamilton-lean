"""Check v3 evidence and the inherited v2 files. Use Five.md to run Lean again."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
subprocess.run([sys.executable, "-X", "utf8", "verify.py"], cwd=root, check=True)

def check(ok, message):
    if not ok:
        raise SystemExit(message)

def read(path):
    raw = (root / path).read_bytes()
    return raw.decode("utf-16" if raw.startswith((b"\xff\xfe", b"\xfe\xff")) else "utf-8-sig")

sources = [root / "Five.lean", *sorted((root / "Five").glob("*.lean"))]
modules = [p.relative_to(root).with_suffix("").as_posix().replace("/", ".") for p in sources]
replayed = read("work/five-replay.log").splitlines()
check(sorted(replayed) == sorted("replaying " + m for m in modules), "Five replay mismatch")
types = read("work/five-types.log")
build = read("work/five-build.log")
check("Build completed successfully" in build, "No completed build")
check(not re.search(r"error:|warning:|sorryAx", types + build), "Inspect diagnostics")
axioms = []
for path in sources + [root / "FiveCheck.lean"]:
    src = read(path)
    check(not re.search(r"\b(sorry|admit|sorryAx|native_decide|unsafe|implemented_by)\b", src),
          "Inspect " + str(path))
    axioms.extend((path.name, a) for a in re.findall(r"^\s*axiom\s+(\S+)", src, re.M))
check(axioms == [("Containers.lean", "hypergeometric")], str(axioms))
records = re.findall(r"'Sharp\.Paper\.([^']+)' depends on axioms:\s*\[([^\]]*)\]", types)
standard = {"propext", "Classical.choice", "Quot.sound"}
actual = {n: {x.strip().split(".")[-1] for x in a.split(",") if x.strip() not in standard}
          for n, a in records}
expected = dict.fromkeys(["clone_normal", "clone_robust", "join", "absorb",
                          "host_of_subgraph", "ordered_gaps", "simple_join"], set())
expected.update(walk={"PSou_2_2"}, sample={"hypergeometric"})
check(actual == expected, str(actual))
for name in ["clone_normal", "clone_robust", "join", "absorb", "walk", "sample"]:
    check("Sharp.Paper." + name + " " in types, "Missing type for " + name)
checkpoint = root / "graph-research/checkpoints/000012.json"
if checkpoint.exists():
    hashes = json.loads(read(checkpoint))["hashes"]
    for p in sources + [root / s for s in ("FiveCheck.lean", "Five.md", "verify_five.py",
                           "lakefile.five.toml", "work/five-build.log", "work/five-types.log",
                           "work/five-replay.log")]:
        check(hashes.get(p.relative_to(root).as_posix()) == hashlib.sha256(p.read_bytes()).hexdigest(),
              "v3 checksum mismatch for " + str(p))
print(f"Five: {len(modules)} replayed modules, {len(actual)} axiom checks, all passed.")
print("Additional inputs for these five lemmas: PSou_2_2 (walk), hypergeometric (sample).")
