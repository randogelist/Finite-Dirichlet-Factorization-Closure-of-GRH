# Finite Dirichlet Factorization Closure of Published GRH

Use [CI_ROUTING.json](CI_ROUTING.json) for new provider work on WSL-Leaner. The native cache on E: holds generated binaries. GitHub artifact uploads and Netcup dispatch are disabled.

This repository is the governed formalization project for the paper-facing theorem:

> **Finite Dirichlet Factorization Closure of Published GRH**

## Project goal

Externally verify and publish the Lean theorem

```lean
PUBLISHED_DIRICHLET_GRH_FINITE_FACTORIZATION_CLOSURE :
  FiniteDirichletFactorizationGRH
```

from the exact published anchor

```lean
LFunction_eq_zero_re : DirichletLZerosOnLine
```

by proving the asymmetric equivalence

```text
FRONTIER_PUBLISHED
  -> FiniteDirichletFactorizationGRH      nontrivial finite-factor closure

FiniteDirichletFactorizationGRH
  -> FRONTIER_PUBLISHED                   singleton identity specialization
```

## Canonical endpoints

- `EP000001 FRONTIER_PUBLISHED := DirichletLZerosOnLine`
- `EP000002 FiniteDirichletFactorizationGRH`

## Canonical bridges

- `BR000001 FRONTIER_PUBLISHED -> FiniteDirichletFactorizationGRH`
- `BR000002 FiniteDirichletFactorizationGRH -> FRONTIER_PUBLISHED`

## Structural phase

```text
SPINE_CONSTRUCTION
```

Active Spine: `Spine_0001`.

## Evidence state

```text
NETCUP_WORK_PASS (exact external source overlay)
EXACT_SOURCE_STAGED (active Spine branch)
```

The exact conditional module sources were compiled and audited on Netcup as the external WORK-0002 overlay (run 45540466620). The matching source bytes reside on [`spine/Spine_0001/top` at `33cae673`](https://github.com/randogelist/Finite-Dirichlet-Factorization-Closure-of-GRH/commit/33cae6737d1bdb47692d1eeb94bb6cc98701d95b), tree `34fb7b1f24f863d2c272689ca3a57e74ba44ad45`. Netcup verified a clean checkout in staging run 45542301666. Main holds architecture and evidence only. See `evidence/work/NETCUP_WORK_PASS_45540466620.json` and `evidence/work/EXACT_SOURCE_PROVENANCE.json`. The work pass proves the conditional equivalence with the GRH proposition; it does not admit the proposed published witness. No Netcup final pass, published binary, frozen bridge, or sealed Spine is claimed.

## Execution policy

- Local Lean and Lake execution are forbidden.
- Assistant-side Lean and Lake execution are forbidden.
- The WSL-Leaner pool on E: is the target for new work. Lean or kernel execution requires separate authorization.
- Project CI may inspect source and read historical receipts. Netcup dispatch and fallback are retired.
- If WSL-Leaner is unavailable, retain the work as pending.
- Prepared source is not verified proof.
- Unknown evidence is never treated as a pass.

## Candidate dependency pins

Published source candidate:

```text
repository: CocoSgt/riemann-hypothesis-lean
commit:     7cbf7a0c32fca1badf05931879a37c3f8a2b03b4
theorem:    LFunction_eq_zero_re
statement:  DirichletLZerosOnLine
Lean:       4.33.1
Mathlib:    0df444a360eaa60ab8c11dca51a86af692955474
```

These are dependency candidates, not admitted binary evidence for this project.

## Governance

This project follows `randogelist/workflows-paradise` at the exact commit recorded in `WORKFLOW_PROVIDER.json`.

The repository `main` branch contains architecture, canonical endpoints, registries, and integrated status only. Active proof development belongs on governed Spine, bridge-assembler, endpoint-recompiler, adapter, or seal branches.

## Current certification gate

`SPINE_COMPILED` reached by WORK-0002 (10.655 s). `NETCUP_CLEAN_EXACT_SOURCE_STAGED` reached for FINAL-0001. Finalization remains disabled; independent finalizer, dependency attestation and trusted signer configuration are pending. See `evidence/finalization/FINAL-0001/source-staging-evidence.json`.
