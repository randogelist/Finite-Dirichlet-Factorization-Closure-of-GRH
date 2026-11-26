#!/usr/bin/env bash
# On the authorized Netcup build worker: bash netcup-build.sh PROJECT [LOG_PARENT]
# PROJECT must have its pinned, persistent .lake/packages and toolchain provisioned.
set -euo pipefail

if (( $# < 1 || $# > 2 )); then
  echo "Usage: bash netcup-build.sh PROJECT [LOG_PARENT]" >&2
  exit 2
fi
project=$(realpath -- "$1")
log_parent=$(realpath -m -- "${2:-$project/.lake/compact-grh-logs}")
mkdir -p -- "$log_parent"
run=$(mktemp -d "$log_parent/run-XXXXXXXX")
printf 'Build logs: %s\n' "$run"
cd "$project"
pin=leanprover/lean4:v4.33.0
commit=d8b18978322de05a8f3dba51ef03cf5461676c17
[[ $(<lean-toolchain) == "$pin" ]] || { echo 'Unexpected lean-toolchain' >&2; exit 1; }
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN LEAN_GITHASH LAKE_OVERRIDE_LEAN
export ELAN_TOOLCHAIN="$pin"
lean_version=$(elan run "$pin" lean --version)
printf '%s\n' "$lean_version" | tee "$run/toolchain.log"
if [[ $lean_version != "Lean (version 4.33.0,"* || $lean_version != *"commit $commit,"* ]]; then
  echo 'Expected the official Lean 4.33.0 release commit' >&2
  exit 1
fi

# These are the upstream public declarations, statement definitions and audit,
# plus this port's locked dependency graph.
sha256sum --check --strict <<'HASHES'
e831c518e29e2f1bc06965cda6fed7a8ea77740915c64fdbb96639126ff1c013  src/Main.lean
79ef7ca776e42abe1f46caee13ea09bd19f1e2d0b1620d8d5d200258f33b47bf  src/Statements.lean
9d6e2aae8260e4926914e3cd61d9117f5221f168de1fdc2c671d883abc25594f  scripts/PrintAxioms.lean
0cf72b40a7674e627e43daaec16eb7bd5d8926361baa15bfddb2f03850ecc0a8  lake-manifest.json
HASHES
python3 - <<'PY' | tee "$run/dependencies.log"
import json
import pathlib
import subprocess

manifest = json.loads(pathlib.Path("lake-manifest.json").read_text())
locked = {dep["name"]: dep for dep in manifest["packages"]}
overrides = pathlib.Path(".lake/package-overrides.json")
if overrides.exists():
    for entry in json.loads(overrides.read_text()).get("packages", []):
        if entry != locked.get(entry["name"]):
            raise SystemExit(f"Lake override differs from the verified lock for {entry['name']}")
for dep in manifest["packages"]:
    path = (pathlib.Path(manifest["packagesDir"]) / dep["name"]).resolve()
    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", "-C", path, *args], text=True).strip()
    if pathlib.Path(git("rev-parse", "--show-toplevel")).resolve() != path:
        raise SystemExit(f"Missing dependency checkout: {path}")
    dirty = git("status", "--porcelain", "--untracked-files=normal", "--ignore-submodules=none")
    if git("rev-parse", "HEAD") != dep["rev"] or dirty:
        raise SystemExit(f"Expected clean {dep['name']} at {dep['rev']} in {path}")
    print(dep["name"], dep["rev"])
PY

# The only external module imported by this compact tree is Mathlib. Ask Lake
# to traverse that package's module dependencies with rebuilds disabled before
# allowing the project build. A stale dependency returns exit 3 via pipefail.
elan run "$pin" lake --no-cache --no-build build @mathlib/+Mathlib 2>&1 | tee "$run/dependency-cache.log"

elan run "$pin" lake --no-cache build +Main 2>&1 | tee "$run/build.log"
elan run "$pin" lake env lean scripts/PrintAxioms.lean 2>&1 | tee "$run/axioms.log"
python3 - "$run/axioms.log" <<'PY'
import pathlib
import re
import sys

output = pathlib.Path(sys.argv[1]).read_text()
expected = {
    "riemannHypothesis", "riemannZeta_eq_zero_re", "LFunction_ne_zero_of_half_lt_re",
    "LFunction_eq_zero_re", "LFunction_eq_zero_re_of_isPrimitive",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = re.findall(r"^'([^'\n]+)' depends on axioms:\s*\[([^\[\]]*)\]", output, re.MULTILINE)
if len(reports) != len(expected) or {name for name, _ in reports} != expected:
    raise SystemExit("Missing, duplicate or unexpected axiom report")
for name, values in reports:
    if {value.strip() for value in values.split(",")} != allowed:
        raise SystemExit(f"Unexpected axioms for {name}: {values}")
PY
printf 'COMPACT_GRH_4330_BUILD_AND_FIVE_AXIOM_REPORTS_OK | logs=%s\n' "$run"
