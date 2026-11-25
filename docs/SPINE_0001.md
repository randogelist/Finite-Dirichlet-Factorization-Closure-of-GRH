# Spine_0001 — Published GRH to Finite Dirichlet Factorization Closure

## Goal

Assemble and externally verify the asymmetric equivalence

```text
A0 = FRONTIER_PUBLISHED
  -> A1 = FiniteDirichletFactorizationGRH

A1
  -> A0
```

with headline root:

```lean
PUBLISHED_DIRICHLET_GRH_FINITE_FACTORIZATION_CLOSURE :
  FiniteDirichletFactorizationGRH
```

## Canonical nodes

### A0 / EP000001

```lean
FRONTIER_PUBLISHED := DirichletLZerosOnLine
```

Candidate external witness:

```lean
LFunction_eq_zero_re : DirichletLZerosOnLine
```

Status: `SOURCE_CANDIDATE`; not frozen in this repository.

### A1 / EP000002

```lean
FiniteDirichletFactorizationGRH
```

Intended meaning: every function equipped with an exact finite factorization

```text
F(s) = correction(s) * product_i L(s, chi_i)
```

whose correction is nonzero in the open critical strip has all of its critical-strip zeros on `Re(s)=1/2`.

Status: `PROPOSED`.

## Bridge BR000001

```lean
FRONTIER_PUBLISHED_IMP_FINITE_DIRICHLET_FACTORIZATION_GRH :
  FRONTIER_PUBLISHED -> FiniteDirichletFactorizationGRH
```

Proof spine:

1. rewrite a zero of `F` using the factorization certificate;
2. eliminate the nonzero correction factor;
3. extract a zero factor from the finite product;
4. apply `FRONTIER_PUBLISHED` to that Dirichlet character.

Role: nontrivial forward closure.

Status: `NETCUP_WORK_PASS` (WORK-0002 overlay; not frozen).

## Bridge BR000002

```lean
FINITE_DIRICHLET_FACTORIZATION_GRH_IMP_FRONTIER_PUBLISHED :
  FiniteDirichletFactorizationGRH -> FRONTIER_PUBLISHED
```

Proof spine:

1. choose the singleton identity factorization `F(s)=L(s,chi)`;
2. apply the universal factorization theorem.

Role: trivial specialization.

Status: `NETCUP_WORK_PASS` (WORK-0002 overlay; not frozen).

## Identity

```lean
FINITE_DIRICHLET_FACTORIZATION_GRH_IFF_FRONTIER_PUBLISHED :
  FiniteDirichletFactorizationGRH <-> FRONTIER_PUBLISHED
```

The logical equivalence must retain the proof-direction asymmetry in its documentation and audit.

## Root atlas

```lean
PUBLISHED_DIRICHLET_GRH_FINITE_FACTORIZATION_CLOSURE_ATLAS
```

Expected components:

- forward bridge;
- reverse bridge;
- asymmetric equivalence;
- unconditional root instantiated by the published witness.

## Branch allocation

```text
spine/Spine_0001/top
  canonical source endpoint and dependency adapter

spine/Spine_0001/bottom
  canonical destination endpoint and factorization certificate

bridge_assembler/Spine_0001/top/frontier-published-to-finite-factorization
  BR000001 only

bridge_assembler/Spine_0001/bottom/finite-factorization-to-frontier-published
  BR000002 only
```

## Current obstruction

```text
BLOCKED_EDGE
  candidate published source -> admitted canonical A0

CAUSE
  no matching Netcup final receipt or composable binary is registered

UNRESOLVED_REQUIREMENT
  prepare exact source against the pinned Lean 4.33.1 / Mathlib environment,
  externally compile and audit it on Netcup, and publish the authenticated
  binary receipt before freezing A0.
```

## Conditional work checkpoint

WORK-0002 compiled both implications, their equivalence and conditionalSpine with standard axioms only. Exact source commit `33cae6737d1bdb47692d1eeb94bb6cc98701d95b` is staged cleanly on Netcup. No final pass, frozen bridge or sealed Spine is claimed. The upstream GRH witness remains unadmitted.
