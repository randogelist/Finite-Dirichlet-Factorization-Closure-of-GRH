# grh-compact to Lean 4.33: source inventory and proposed work lanes

Status: B-tier source inventory; migration NOT completed; workers NOT registered.
Branch role: observer discovery. No source has been ported or compiled here.

## Exact source and destination

- Source: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact
- Source commit: `72fead102f663d5c7a407964a13dc0cf9d977207`
- Source toolchain: `leanprover/lean4:v4.35.0`; source Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Destination base: `spine/Spine_0001/top` at `33cae6737d1bdb47692d1eeb94bb6cc98701d95b`.
- Destination toolchain: `leanprover/lean4:v4.33.1`; Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`. The complete destination dependency pins are in `evidence/work/EXACT_SOURCE_PROVENANCE.json`.
- Workflow provider pin: `907982e75e97f285a5461cba0ed2511122698be6`.

Upstream and destination `Statements.lean` have the same Git blob `1cd1bce93344065936b2b392b23306254e0785ef`. The destination defines `FRONTIER_PUBLISHED` as an abbreviation for `DirichletLZerosOnLine`. This is a static source comparison, not a cross-version binary, semantic, or kernel check.

## Endpoint route

Upstream states `LFunction_eq_zero_re : DirichletLZerosOnLine` with body `New.zeros_on_line New.grh`. Its reported proof chain includes `DataExist`, `LongForms`, `star_inequality`, `eventually_primeError_le_rpow`, and `New.grh`. The source README reports about 76,000 code lines across 573 Lib and 219 New files. These counts and upstream build/axiom claims are upstream reports, not our Lean 4.33 verification.

After the complete required dependency closure has been migrated and checked in the *same* destination environment with the same canonical Statements module, a candidate root composition is:

```lean
FiniteDirichletFactorizationClosure.conditionalSpine LFunction_eq_zero_re
```

This expression is an uncompiled design target, not a theorem in this branch. Do not import two copies of Statements or treat 4.35 artifacts as 4.33 artifacts. The original project anchor and conditional work receipt remain unchanged.

## Eight proposed work lanes

These are planning assignments, not registered Netcup workers, separate bridge claims, or evidence of concurrency. Their exact module boundaries, targets, branch names, and dependencies must be resolved from the import DAG before registration.

| Lane | Proposed scope | Status |
| --- | --- | --- |
| 01 | Pin toolchain/dependencies, compare canonical endpoint and build import DAG | UNREGISTERED |
| 02 | Port global Mathlib compatibility layer, including Lib/General/LinearAlgebra/Base.lean | UNREGISTERED |
| 03 | Port required Lib algebra and number theory foundations | UNREGISTERED |
| 04 | Port required Lib analytic and representation background | UNREGISTERED |
| 05 | Port New admissible data and existence components | UNREGISTERED |
| 06 | Port columns, seesaw and short/enough-form components | UNREGISTERED |
| 07 | Port rows, heights, twists and long-form components | UNREGISTERED |
| 08 | Port endgame and assemble the canonical endpoint adapter | UNREGISTERED |

These lanes need not be independent; schedule only after their actual dependencies are resolved. Each actual bridge branch must carry one explicit canonical signature with no hidden mathematical premises.

## First obstruction and execution gate

**Blocked edge:** source candidate -> migrated, admitted `FRONTIER_PUBLISHED`.

**Cause:** the upstream proof closure has not been ported to the destination environment; no authenticated, scoped, active GRH worker registration or source-matched Netcup compilation receipt has been identified. The historical Test03 six-worker run was a scoped Testboke integration experiment, not an eight-worker GRH registration.

**Requirement:** establish an authorized persistent Netcup compiler/relay and attest exact toolchain and dependency cache; determine a source and module inventory, then register each real worker with its exact branch, target and source/environment bindings. Follow the import DAG, collect diagnostics and record the first compilation or derivation obstruction. Do not use local Lean/Lake or GitHub-hosted compilation. No status is promoted by this inventory.

Upstream source reuse must preserve applicable Apache-2.0 license, copyright, NOTICE and attribution, and mark modifications. This document links to upstream and does not copy its proof files.

The existing WORK-0002 pass applies to the conditional destination spine only. No port, GRH witness admission, Netcup final pass, published binary, frozen bridge or sealed spine is claimed here.
