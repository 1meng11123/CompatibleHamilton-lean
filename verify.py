"""Optional verification of the distributed source tree and recorded Lean checks."""
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def log(name):
    raw = (root / "work" / name).read_bytes()
    return raw.decode("utf-16" if raw[:2] in (b"\xff\xfe", b"\xfe\xff") else "utf-8-sig")


sources = [root / "Sharp.lean", *sorted((root / "Sharp").glob("*.lean"))]
modules = {file.relative_to(root).with_suffix("").as_posix().replace("/", ".") for file in sources}
replayed = log("replay11.log").splitlines()
require(sorted(replayed) == sorted("replaying " + m for m in modules), "Replay list mismatch")
require("Build completed successfully" in log("build11.log"), "No successful build")
print(f"Recorded build and replay match all {len(modules)} library modules.")

actual = {}
for file in sources + [root / "Audit.lean"]:
    text = file.read_text(encoding="utf-8")
    require(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe|implemented_by)\b", text),
            f"Review {file.name}")
    for name in re.findall(r"^\s*axiom\s+(\S+)", text, re.MULTILINE):
        require(name not in actual, "Duplicate axiom")
        actual[name] = file.name
require(actual == {"BDGL_1_6": "External.lean", "PSou_2_2": "Nibble.lean"}, str(actual))

audit = log("audit11.log")
require(not re.search(r"\b(?:error|warning):|sorryAx", audit), "Inspect audit output")
records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit)
standard = {"propext", "Classical.choice", "Quot.sound"}
deps = {n: {x.strip().split(".")[-1] for x in a.split(",") if x.strip() not in standard}
        for n, a in records}
checks = re.findall(r"^#print axioms (\S+)", (root / "Audit.lean").read_text("utf8"), re.MULTILINE)
require(set(checks) == set(deps), "Audit list mismatch")
for name, extra in deps.items():
    require(extra <= actual.keys(), f"Unexpected axiom for {name}: {extra}")
for name in ("dirac_threshold", "endpoint_all", "lower_range", "Sharp.dirac", "Sharp.exceptional"):
    require(deps[name] == {"PSou_2_2"}, name)
for name in ("Sharp.full", "formula_all", "Sharp.finite_window", "Sharp.relaxed"):
    require(deps[name] == set(actual), name)
for name in ("Sharp.dirac_absorption", "Sharp.Link.join", "Sharp.Link.absorb", "Sharp.Link.balance",
             "Sharp.Link.dichotomy", "Sharp.finite_formula", "Sharp.weighted_all"):
    require(not deps[name], name)
print(f"Recorded audit covers {len(deps)} declarations. External axioms: {sorted(actual)}")

for doc in root.glob("*.md"):
    for path in re.findall(r"\]\(([^)]+)\)", doc.read_text(encoding="utf-8")):
        if not path.startswith(("http:", "https:", "#")):
            require((root / path.split("#")[0]).is_file(), f"Missing link: {path}")
require(sha(root / "source/main.tex").upper() in (root / "README.md").read_text("utf8"),
        "TeX digest mismatch")
manifest = root / "SHA256SUMS"
if manifest.is_file():
    for entry in manifest.read_text(encoding="utf8").splitlines():
        digest, name = entry.split("  ", 1)
        path = (root / name).resolve()
        require(root in path.parents and sha(path) == digest, f"Hash mismatch: {name}")
    latest = max((root / "graph-research/checkpoints").glob("*.json"))
    for name, digest in json.loads(latest.read_text("utf8"))["hashes"].items():
        path = (root / name).resolve()
        require(root in path.parents and sha(path) == digest, f"Checkpoint mismatch: {name}")
    print(f"Manifest and checkpoint {latest.name} match.")
print("Evidence checks passed. To recheck proofs use the Lean commands in README.md.")
