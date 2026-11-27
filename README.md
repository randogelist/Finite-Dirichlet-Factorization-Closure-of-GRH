# Finite Dirichlet Factorization Closure of Published GRH

## Compact GRH on Lean 4.33.0

The target is the [794-module compact GRH project](grh-compact/) at Lean 4.33.0. The v14 Windows log records 94 built modules and 673 replays. `Lib.CM.KroneckerLimit.LogTheta` compiled in 167 seconds. `New.Curve.JetDivisibility` left a coefficient equality open and `New.RealPlace.BandLimits` reached 16 million heartbeats in 855 seconds. The other 25 modules depend on at least one of those two. The next Windows excerpt again reports the jet coefficient equality after 144 seconds. This revision identifies the evaluation map with its subtype coordinates before polynomial expansion and closes remaining definitionally equal coefficients by reflexivity. The `BandLimits` proof from v15 is retained. Its retry result is pending. Verification of `+Main` and its five endpoint axiom reports awaits an authenticated Netcup work request for this revision. The evidence below records earlier work on the enclosing finite-factorization project.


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
EXACT_SOURCE_FINALIZATION_CANDIDATE (this branch)
```

The exact conditional module sources were compiled and audited on Netcup as the external WORK-0002 overlay (run 45540466620). This branch now contains their matching source bytes for clean exact-source finalization. See `evidence/work/NETCUP_WORK_PASS_45540466620.json` and `evidence/work/EXACT_SOURCE_PROVENANCE.json`. The work pass proves the conditional equivalence with the GRH proposition; it does not admit the proposed published witness. No Netcup final pass, published binary, frozen bridge, or sealed Spine is claimed.

## Execution policy

- Local Lean and Lake execution are forbidden.
- Assistant-side Lean and Lake execution are forbidden.
- Authorized Lean execution is Netcup only.
- GitHub Actions may relay explicit authenticated Netcup requests, retrieve diagnostics, verify receipts and hashes, and publish unchanged Netcup artifacts. It must not compile Lean or Lake, directly or through child processes, or launch the compiler service.
- Netcup uses an independently managed persistent compiler service. Work requests must not silently update pinned dependencies or rebuild the base.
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
