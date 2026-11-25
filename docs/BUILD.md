# Governed Build and Evidence Policy

## Execution authority

Lean and Lake execution are forbidden locally and on the assistant side.

The authorized compiler is the persistent Netcup environment only.

GitHub Actions must not compile Lean. Its permitted role is:

- static validation and explicitly authorized authenticated Netcup relay;
- authenticated Netcup receipt verification;
- exact source and binary hash verification;
- publication of the unchanged Netcup package.

## Candidate environment

The current candidate published dependency uses:

```text
Lean:    leanprover/lean4:v4.33.1
Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474
Source:  CocoSgt/riemann-hypothesis-lean@7cbf7a0c32fca1badf05931879a37c3f8a2b03b4
```

These values are candidates until admitted by an exact source-matched Netcup final pass.

## Required final-pass checks

A Netcup finalization must verify:

```text
repository and exact source commit
clean Git tree
Lean toolchain
Lake manifest and dependency commits
exact target modules
theorem names and exact types
transitive axiom reports
source hashes
compiled .olean/.ilean hashes
complete archive hash
authenticated receipt
```

## Required output package

The final package should conform to `SPINAL_COMPOSABLE_BINARY_V1` and contain:

```text
receipt.json
receipt.hmac
bundle.tar.gz
manifest.json
lean-toolchain
lake-manifest.json
source/
lib/lean/
audit/exact-type.txt
audit/axioms.txt
audit/checker.txt
audit/file-sha256.txt
```

## Current status

```text
Lean source:             EXACT_SOURCE_STAGED (active Spine branch)
Netcup work pass:        WORK-0002_EXTERNAL_OVERLAY
Netcup final pass:       NONE
CI-published binary:     NONE
Frozen endpoint:         NONE
Frozen bridge:           NONE
Integrated seal:         NONE
```

The committed root package manifest is derived from the exact upstream manifest with only the root package name changed. All dependency revisions are unchanged. The Lake configuration is prepared, not tested; the finalizer should use the pinned direct-Lean environment and clean candidate output, not invoke dependency updates. `Statements.lean` is the exact upstream statement file, not a replacement definition or proof of GRH. No upstream `Main` import.

The clean exact source revision `33cae6737d1bdb47692d1eeb94bb6cc98701d95b` was staged by Netcup run 45542301666. Main holds metadata and evidence only. FINAL-0001 is disabled pending independent finalizer deployment, dependency content attestation, trusted signer and exact authorization.
