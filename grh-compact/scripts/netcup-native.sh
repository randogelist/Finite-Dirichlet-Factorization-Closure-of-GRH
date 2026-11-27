#!/usr/bin/env bash
# Work request entry point for the registered Netcup service and its persistent project cache.
# bash scripts/netcup-native.sh EXPECTED_SOURCE_COMMIT [ORIGINAL_FORMALISM_CHECKOUT]
set -euo pipefail
if [[ ${GITHUB_ACTIONS:-false} == true ]]; then
  echo 'GitHub Actions may relay the request only. The registered Netcup service runs this script.' >&2; exit 1
fi
if (( $# < 1 || $# > 2 )) || [[ ! $1 =~ ^[0-9a-f]{40}$ ]]; then
  echo 'Expected the full source commit and optionally the original Formalism checkout.' >&2
  exit 2
fi
expected=$1
project=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$project"
[[ $(git rev-parse --show-prefix) == "grh-compact/" ]] || {
  echo 'Expected the tracked grh-compact project at the registered repository commit.' >&2; exit 1;
}
pin=leanprover/lean4:v4.33.0
compiler=d8b18978322de05a8f3dba51ef03cf5461676c17
manifest=0cf72b40a7674e627e43daaec16eb7bd5d8926361baa15bfddb2f03850ecc0a8
target=+RHNative
audit=scripts/AuditRHNative.lean
[[ $(git rev-parse HEAD) == "$expected" && $(<lean-toolchain) == "$pin" ]] || {
  echo 'The checkout or toolchain differs from the registered work request.' >&2; exit 1;
}
[[ -d .lake/packages ]] || { echo 'Missing provisioned Lake dependency cache.' >&2; exit 1; }
exec 9>.lake/rh-native-work.lock
flock -x 9
mkdir -p .lake/rh-native-runs
run=$(mktemp -d "$project/.lake/rh-native-runs/run-XXXXXXXX")
printf 'Netcup work logs: %s\n' "$run"
printf '%s  lake-manifest.json\n' "$manifest" | sha256sum --check --strict
source_check() {
  [[ $(git rev-parse HEAD) == "$expected" ]] && git diff --quiet "$expected" -- . || {
    echo 'Committed compact source or configuration changed during this request.' >&2; return 1;
  }
}
source_check
prepare=scripts/native-sources/prepare_sources.py
git ls-files --error-unmatch -- src/RHNative.lean "$audit" scripts/netcup-native.sh \
  "$prepare" scripts/native-sources/formalism-sources.json >/dev/null
options=()
if (( $# == 2 )); then options+=(--checkout "$2"); fi
python3 "$prepare" . "${options[@]}" | tee "$run/source-preparation.log"

source_inventory() {
  python3 - <<'PY'
import hashlib
import json
from pathlib import Path
import subprocess

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

tracked = set(subprocess.check_output(["git", "ls-files", "-z", "--", "src"]).decode().split("\0"))
source_lock = Path("scripts/native-sources/formalism-sources.json")
locks = {item["path"]: item["sha256"] for item in json.loads(source_lock.read_text())["files"]}
sources = {}
for path in sorted(Path("src").rglob("*.lean")):
    name = path.as_posix()
    value = digest(path)
    if name not in tracked and value != locks.get(name):
        raise SystemExit(f"Unbound source file: {name}")
    sources[name] = value
for name, value in locks.items():
    if sources.get(name) != value:
        raise SystemExit(f"Missing or changed locked source: {name}")
for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "scripts/AuditRHNative.lean",
             "scripts/netcup-native.sh", "scripts/native-sources/prepare_sources.py", str(source_lock)):
    sources[name] = digest(Path(name))
print(json.dumps(sources, sort_keys=True))
PY
}

source_inventory > "$run/source-inventory.json"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN LEAN_GITHASH LAKE_OVERRIDE_LEAN
export ELAN_TOOLCHAIN="$pin"
version=$(elan run "$pin" lean --version)
printf '%s\n' "$version" > "$run/toolchain.log"
[[ $version == "Lean (version 4.33.0,"* && $version == *"commit $compiler,"* ]] || {
  echo 'The provisioned compiler does not match the official release.' >&2; exit 1;
}
dependency_inventory() {
  python3 - <<'PY'
import json
from pathlib import Path
import subprocess

manifest = json.loads(Path("lake-manifest.json").read_text())
packages = {entry["name"]: entry for entry in manifest["packages"]}
overrides = Path(".lake/package-overrides.json")
if overrides.exists():
    for entry in json.loads(overrides.read_text())["packages"]:
        if packages.get(entry["name"]) != entry:
            raise SystemExit("Unexpected dependency override: " + entry["name"])
for name, entry in sorted(packages.items()):
    checkout = (Path(manifest["packagesDir"]) / name).resolve()
    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", "-C", str(checkout), *args], text=True).strip()
    if (Path(git("rev-parse", "--show-toplevel")).resolve() != checkout
            or git("rev-parse", "HEAD") != entry["rev"]
            or git("status", "--porcelain", "--untracked-files=normal", "--ignore-submodules=none")):
        raise SystemExit(f"Missing or changed dependency checkout: {name}")
    print(name, entry["rev"])
PY
}
dependency_inventory | tee "$run/dependencies.log"
elan run "$pin" lake --no-cache --no-build build @mathlib/+Mathlib 2>&1 | tee "$run/dependency-cache.log"
elan run "$pin" lake --no-cache build "$target" 2>&1 | tee "$run/build.log"
elan run "$pin" lake env lean -DwarningAsError=true "$audit" 2>&1 | tee "$run/axioms.log"
source_check
source_inventory > "$run/source-inventory-after.json"
cmp "$run/source-inventory.json" "$run/source-inventory-after.json"
dependency_inventory > "$run/dependencies-after.log"
cmp "$run/dependencies.log" "$run/dependencies-after.log"
python3 - "$run" "$expected" "$compiler" <<'PY'
import hashlib
import json
from pathlib import Path
import re
import sys

run, source, compiler = Path(sys.argv[1]), sys.argv[2], sys.argv[3]
expected = {f"RHNative.{name}" for name in (
    "primeWindowBound_iff_integral", "fourthTail_tendsto_zero", "fourthPowerWindowBudget",
    "riemannHypothesis_of_fourthPower", "riemannHypothesis_of_primeWindow",
)}
allowed = {"propext", "Classical.choice", "Quot.sound"}
output = (run / "axioms.log").read_text()
pattern = r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\[\]]*)\]|does not depend on any axioms)[ \t]*\r?$"
matches = re.findall(pattern, output, re.MULTILINE)
if len(matches) != len(expected) or {name for name, _ in matches} != expected:
    raise SystemExit("Missing, unexpected or duplicate native axiom report")
axioms = {}
for name, values in matches:
    items = sorted(value.strip() for value in values.split(",") if value.strip())
    if not set(items) <= allowed:
        raise SystemExit(f"Unexpected axioms for {name}: {items}")
    axioms[name] = items

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

modules = [Path("src/RHNative.lean"), *sorted(Path("src/RHNative").rglob("*.lean"))]
artifacts = [Path(".lake/build/lib/lean") / m.relative_to("src").with_suffix(".olean") for m in modules]
record = {"result": "NATIVE_RH_ARITHMETIC_AND_CONDITIONAL_IMPLICATIONS_CHECKED",
          "evidence_kind": "worker_work_result_requiring_authenticated_relay",
          "unconditional_rh": False, "prime_window_instantiated": False, "finalized": False,
          "published": False,
          "target": "+RHNative", "source_commit": source, "compiler_commit": compiler,
          "source_inventory_sha256": sha(run / "source-inventory.json"), "axioms": axioms,
          "module_sha256": {str(p): sha(p) for p in artifacts},
          "log_sha256": {p.name: sha(p) for p in sorted(run.glob("*.log"))}}
(run / "work-result.json").write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
print("Native arithmetic and conditional RH implications checked. Work record:", run / "work-result.json")
PY
