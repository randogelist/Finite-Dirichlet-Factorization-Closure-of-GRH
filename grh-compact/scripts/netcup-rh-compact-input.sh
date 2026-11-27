#!/usr/bin/env bash
# Entry point of the authenticated Netcup service. Invoke with the registered source SHA.
# The service authenticates the work. This script only produces its local work record.
set -euo pipefail
if [[ ${GITHUB_ACTIONS:-false} == true ]]; then
  echo 'Send this work request through the Netcup service.' >&2
  exit 1
fi
if [[ $# != 1 || ! $1 =~ ^[0-9a-f]{40}$ ]]; then
  echo 'Usage: bash scripts/netcup-rh-compact-input.sh FULL_SOURCE_COMMIT' >&2
  exit 2
fi
expected=$1
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
[[ $(git rev-parse --show-prefix) == grh-compact/ && -d .lake/packages ]] || {
  echo 'Expected the committed grh-compact checkout with a provisioned dependency cache.' >&2
  exit 1
}
exec 9>.lake/rh-native-work.lock
flock -x 9
mkdir -p .lake/rh-native-runs
run=$(mktemp -d "$PWD/.lake/rh-native-runs/compact-input-XXXXXXXX")
echo "Netcup work logs: $run"
pin=leanprover/lean4:v4.33.0
compiler=d8b18978322de05a8f3dba51ef03cf5461676c17
audit=scripts/AuditRHCompactInput.lean
inspect=scripts/audit-rh-compact-input.py
inventory() {
  [[ $(git rev-parse HEAD) == "$expected" && $(<lean-toolchain) == "$pin" ]]
  git diff --exit-code "$expected" -- . >/dev/null
  [[ ! -e lakefile.lean ]] || { echo 'Unexpected Lake configuration override.' >&2; return 1; }
  git ls-files --error-unmatch -- "$audit" "$inspect" "scripts/netcup-rh-compact-input.sh" \
      lean-toolchain lake-manifest.json lakefile.toml >/dev/null
  python3 "$inspect" inventory
}
inventory > "$run/inputs.json"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN LEAN_GITHASH LAKE_OVERRIDE_LEAN
export ELAN_TOOLCHAIN="$pin"
version=$(elan run "$pin" lean --version)
printf '%s\n' "$version" | tee "$run/compiler.log"
[[ $version == "Lean (version 4.33.0,"* && $version == *"commit $compiler,"* ]]
elan run "$pin" lake --no-cache --no-build build @mathlib/+Mathlib 2>&1 | tee "$run/dependency-cache.log"
elan run "$pin" lake --no-cache build +RHNative.FromCompactArithmetic 2>&1 | tee "$run/build.log"
elan run "$pin" lake env lean -DwarningAsError=true "$audit" 2>&1 | tee "$run/axioms.log"
inventory > "$run/inputs-after.json"
cmp "$run/inputs.json" "$run/inputs-after.json"
python3 "$inspect" record "$run" "$expected" "$compiler"
