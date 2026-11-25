# Current Frontier

## Mathematical state

The finite-factorization implication has a source-matched Netcup work pass:

```text
FRONTIER_PUBLISHED
  -> FiniteDirichletFactorizationGRH
```

by exact finite-product zero extraction and a zero-free correction factor.

The reverse implication is the singleton identity specialization.

The equivalence requires no additional mathematical premise beyond its stated propositions. The unconditional headline still requires admission of the GRH witness `LFunction_eq_zero_re`, which has not been established by this work pass.

## Evidence frontier

The first unresolved edge is not mathematical; it is dependency admission:

```text
candidate published theorem source
  -> canonical admitted FRONTIER_PUBLISHED endpoint
```

The candidate source is pinned in `DEPENDENCY_PINS.json` but has not yet been imported, compiled, and audited in this repository's Netcup-only evidence pipeline.

## Source frontier

The three conditional modules reside on `spine/Spine_0001/top` at `33cae6737d1bdb47692d1eeb94bb6cc98701d95b`; the exact clean checkout is staged on Netcup. Main records metadata and evidence. FINAL-0001 remains disabled pending independent finalizer, dependency attestation and trusted signer.

## Required theorem roots

```lean
FRONTIER_PUBLISHED_IMP_FINITE_DIRICHLET_FACTORIZATION_GRH
FINITE_DIRICHLET_FACTORIZATION_GRH_IMP_FRONTIER_PUBLISHED
FINITE_DIRICHLET_FACTORIZATION_GRH_IFF_FRONTIER_PUBLISHED
PUBLISHED_DIRICHLET_GRH_FINITE_FACTORIZATION_CLOSURE
PUBLISHED_DIRICHLET_GRH_FINITE_FACTORIZATION_CLOSURE_ATLAS
```

## Verification frontier

A result becomes A-tier only after all of the following match one exact Git revision:

- Lean toolchain;
- Mathlib and dependency pins;
- canonical endpoint names and exact types;
- Netcup final compilation;
- theorem-level transitive axiom audit;
- source and binary hashes;
- authenticated receipt;
- unchanged GitHub artifact publication.

Prepared source, a Netcup work pass, or a historical upstream build is not enough.
