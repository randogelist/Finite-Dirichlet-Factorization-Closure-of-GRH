"""Inventory the committed import closure and verify the worker's Lean axiom reports."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

TARGET = "RHNative.FromCompactArithmetic"
REQUIRED = {"RHNative.CompactPrimeError", "RHNative.ZeroExclusion", "New.Endgame.OneSidedCriterion"}
THEOREMS = {"RHNative.CompactPrimeError.eventually_primeError_le_rpow",
            "RHNative.zeroFreeRightStrip_fromCompactArithmetic",
            "RHNative.riemannHypothesis_fromCompactArithmetic"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MANIFEST_SHA = "0cf72b40a7674e627e43daaec16eb7bd5d8926361baa15bfddb2f03850ecc0a8"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git(path, *args):
    return subprocess.check_output(["git", "--no-optional-locks", "-C", str(path), *args],
                                   text=True).strip()


def code_only(source):
    """Mask comments (including nested Lean comments) and string literals before scanning."""
    top = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"', re.DOTALL)
    block = re.compile(r'/-|-/')
    depth, pos, chunks = 0, 0, []
    while m := (block if depth else top).search(source, pos):
        if not depth:
            chunks.append(source[pos:m.start()])
        else:
            chunks.append("\n" * source.count("\n", pos, m.start()))
        token = m.group()
        chunks.append(" " + "\n" * token.count("\n"))
        depth += int(token == "/-") - int(token == "-/")
        pos = m.end()
    if depth:
        raise ValueError("Unterminated Lean comment")
    return "".join(chunks) + source[pos:]


def source_inventory():
    pending, seen = [TARGET], {}
    tracked = set(subprocess.check_output(["git", "ls-files", "-z", "--", "src"]).decode().split("\0"))
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        if name in {"Main", "New.Main"}:
            raise ValueError("Forbidden endpoint import: " + name)
        path = Path("src").joinpath(*name.split(".")).with_suffix(".lean")
        if name.split(".")[0] == "Mathlib":
            if path.exists():
                raise ValueError("Local shadow of " + name)
            continue
        if str(path) not in tracked:
            raise ValueError(f"Unbound module {name} at {path}")
        code = code_only(path.read_text())
        if re.search(r"\b(sorry|admit|sorryAx|axiom|axioms)\b", code):
            raise ValueError("Proof placeholder or axiom in " + str(path))
        for line in code.splitlines():
            if re.match(r"\s*(?:(?:public|private|meta|all)\s+)*import\b", line):
                m = re.fullmatch(r"\s*(?:(?:public|private|meta|all)\s+)*import\s+([\w.]+)\s*", line)
                if not m:
                    raise ValueError("Unrecognized import in " + str(path) + ": " + line)
                pending.append(m[1])
        seen[name] = sha(path)
    if missing := REQUIRED - seen.keys():
        raise ValueError("Required modules missing from the proof closure: " + str(sorted(missing)))
    return seen


def inventory():
    manifest = Path("lake-manifest.json")
    if sha(manifest) != MANIFEST_SHA:
        raise ValueError("Unexpected Lake manifest")
    data = json.loads(manifest.read_text())
    packages = {p["name"]: p for p in data["packages"]}
    overrides = Path(".lake/package-overrides.json")
    if overrides.exists():
        for entry in json.loads(overrides.read_text())["packages"]:
            if packages.get(entry["name"]) != entry:
                raise ValueError("Unexpected dependency override: " + entry["name"])
    for name, entry in packages.items():
        path = (Path(data["packagesDir"]) / name).resolve()
        if (Path(git(path, "rev-parse", "--show-toplevel")).resolve() != path
                or git(path, "rev-parse", "HEAD") != entry["rev"]
                or git(path, "status", "--porcelain", "--untracked-files=normal", "--ignore-submodules=none")):
            raise ValueError("Missing or changed pinned dependency: " + name)
    print(json.dumps({"source_sha256": source_inventory(), "manifest_sha256": MANIFEST_SHA,
                      "dependencies": {k: v["rev"] for k, v in packages.items()}}, sort_keys=True))


def checked_axioms(output):
    report = r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\[\]]*)\]|does not depend on any axioms)[ \t]*\r?$"
    entries = re.findall(report, output, re.MULTILINE)
    if len(entries) != len(THEOREMS) or {key for key, _ in entries} != THEOREMS:
        raise ValueError("Missing, unexpected, or duplicate theorem axiom report")
    result = {}
    for name, values in entries:
        used = [x.strip() for x in values.split(",")] if values else []
        if set(used) - ALLOWED or len(used) != len(set(used)):
            raise ValueError(f"Unexpected axioms for {name}: {values}")
        result[name] = sorted(used)
    return result


def record(run, commit, compiler):
    axioms = checked_axioms((run / "axioms.log").read_text())
    modules = [TARGET, "RHNative.CompactPrimeError", "RHNative.ZeroExclusion"]
    products = {m: sha(Path(".lake/build/lib/lean").joinpath(*m.split(".")).with_suffix(".olean"))
                for m in modules}
    work = {"target": "+" + TARGET, "source_commit": commit, "compiler_commit": compiler,
            "theorem": "RHNative.riemannHypothesis_fromCompactArithmetic",
            "result": "RH_COMPACT_ARITHMETIC_WORK_PASS", "prime_window_instantiated": False,
            "route": "compact weighted prime error to conductor-one zero exclusion",
            "input_inventory_sha256": sha(run / "inputs.json"), "axioms": axioms,
            "module_sha256": products, "log_sha256": {p.name: sha(p) for p in run.glob("*.log")},
            "finalized": False, "published": False}
    path = run / "work-result.json"
    path.write_text(json.dumps(work, sort_keys=True, indent=2) + "\n")
    print(path)


if __name__ == "__main__":
    if sys.argv[1:] == ["inventory"]:
        inventory()
    elif len(sys.argv) == 5 and sys.argv[1] == "record":
        record(Path(sys.argv[2]), sys.argv[3], sys.argv[4])
    else:
        raise SystemExit("Expected inventory or record RUN_DIR COMMIT COMPILER")
