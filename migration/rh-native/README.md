# Conductor-one rebuild from the cyclotomic sum

The opt-in Lean target `+RHNative` starts at `RHNative.W`, the finite sum of
`log (Φₙ(1)) * (1 − fract (N/n))` over integers `2 ≤ n ≤ N`. Its root is
`RHNative.riemannHypothesis_of_primeWindow : PrimeWindowBound → RiemannHypothesis`.
The arithmetic input is open. The target is a source candidate awaiting an
authenticated build at the project's Lean 4.33.0 pin.

| Declaration | Role in the derivation |
|---|---|
| `W_eq_log_factorial` | Identifies the cyclotomic coefficients with Λ and gives the finite factorial/ψ identity. |
| `primeWindowBound_iff_integral` | The finite prime-block estimate is exactly the bound on the signed integral of (t−ψ(t))/t² from m⁴ to 16m⁴. |
| `fourthTail_tendsto_zero` | Uses the classical zero-free-region PNT for the centered sum to fix the tail constant. |
| `fourthPowerWindowBudget` | Telescopes the windows on m, 2m, 4m, … to obtain W(m⁴) ≥ γm⁴−m² for every integer m ≥ 2. |
| `riemannHypothesis_of_fourthPower` | The fourth-power inequality implies the square-root bound for the continuous prime sum. Landau zero exclusion followed by zeta symmetry gives ordinary RH. |

## The arithmetic input

Write `ψ(x) = Σ_{n≤x} Λ(n)`. For all integers m ≥ 2 the desired estimate is

$$
\int_{m^4}^{16m^4} \frac{t-\psi(t)}{t^2}\,dt \le \frac{\log 2}{m^2}.
$$

The finite version sums
`log(k+1) − log(k) − ψ(k)/(k(k+1))` over m⁴ ≤ k < 16m⁴.
The window estimate is sufficient for the target. The root accepts a proof of the
estimate as a theorem argument. The independent fourth-power entry point accepts
a proof of the inequality for W directly.

For the analytic step, set P(x) = x log x − (1+γ)x − Σ Λ(n) max(0,x/n−1),
summing over the positive integers up to x. At an integer N, W(N)−γN is P(N)
plus the logarithmic factorial remainder. The fourth-power bound gives
P(m⁴) ≥ −5m². Interpolation with the positive-part kernel gives
P(x) ≥ −245√x for every real x ≥ 16. The original conductor-one Landau
criterion applies to Gz(x) = −P(x) with sign +1 and exponent 1/2.

## Analytic sources and compiler evidence

The native target uses two upstream lemmas, the zero-free-region PNT
`Formalism.ZF.gzPNT` and the one-sided criterion `Formalism.zetaLandau`.
The manifest in `grh-compact/scripts/native-sources/formalism-sources.json` pins
their complete project import graph, the Git blobs and the per-file SHA-256
hashes. It records the upstream Lean 4.33.1 / Mathlib revisions and the target
4.33.0 revisions. The helper obtains and verifies the 59 original files on the
worker. The import graph excludes the compact RH/GRH endpoints and
`eventually_primeError_le_rpow`.

From the authenticated Netcup work service, the entry point is
`bash scripts/netcup-native.sh EXPECTED_SOURCE_COMMIT [ORIGINAL_FORMALISM_CHECKOUT]`
inside the registered branch checkout's `grh-compact` directory. An existing
pinned Mathlib cache is required. With a local upstream Git checkout, the script
can read all 59 locked blobs offline. Repeating it for a repair commit reuses
the same Lake cache. Each attempt records its logs under `.lake/rh-native-runs`.

The audit checks the types of the arithmetic and RH implications and reports
their kernel axioms. A successful result applies to those conditional
declarations at the recorded source revision. The earlier compact build
receipt belongs to the separate `+Main` target.

## Windows workstation with an existing compact cache

Open **Command Prompt (cmd.exe)**. From a checkout of this branch, run
`migration\rh-native\windows\Run.cmd`. A standalone copy named `Run-RHNative.cmd` also works. On first use it obtains the launcher in
`%LOCALAPPDATA%\RHNative4330`.

The default cache is `C:\G4330\compact-4330\project`. The launcher uses a
separate package configuration for `+RHNative` and shares the existing
compiled Mathlib dependencies. Its first run obtains the 59 locked Formalism
sources and builds missing native dependencies. The console waits for the
shared cache lock when another build is using it. Leave the window open to
pick up committed Lean repairs, or pass `-Once` to exit after one attempt.

A successful local run checks the five declarations in
`scripts/AuditRHNative.lean`, including the conditional RH implication. The
signed-window estimate remains an argument to the theorem. Normal console output lists one module name per line. Compiler errors and their
multiline explanations remain visible. The full Lake output, linter messages and
axiom report are saved in the attempt directory under `rh-native-runs`.

On Windows the launcher also imports the Mathlib module
`Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic` before the full build.
Two isolated reads that fail on that file trigger a backed-up, module-specific
rebuild. When a parallel build fails solely on the same read, the launcher
retries the outstanding native modules in dependency order. The first build
log is `04-build.log` and the incremental retry log is `04-retry.log`.

## Conductor-one entry point from compact arithmetic

Import `RHNative.FromCompactArithmetic` for the source declaration
`RHNative.riemannHypothesis_fromCompactArithmetic : _root_.RiemannHypothesis`.
Its only direct imports are the namespaced arithmetic cut and
`RHNative.ZeroExclusion`. The cut copies the two arithmetic declarations
from lines 117–167 of `grh-compact/src/New/Main.lean` at
`2fd9968c7ce79e371ab8d66f7c86d14099da25e7`. The compact project's
`LICENSE`, `NOTICE` and `ATTRIBUTION.md` apply.

For a putative zero with real part σ between 1/2 and 1, choose
ε = (σ − 1/2)/64. The compact prime-error bound gives the exponent
β − 1 with 1/2 < β = 1/2 + 8ε < σ. Apply the compact one-sided
criterion at modulus 18480 to auxiliary primes congruent to 9239.
At a zeta zero in the open strip, the principal character's pole-removed
function `entireL` vanishes by the principal Euler-factor identity. This
contradicts the criterion. The existing native functional-equation theorem
converts right-strip exclusion into ordinary RH.

This route enters at zero exclusion. The cyclotomic target still takes
`FourthPowerBound` or `PrimeWindowBound` as input. The 4.33.0 source is
prepared for a separate audit on the registered Netcup service. In the
exact checkout, run `bash grh-compact/scripts/netcup-rh-compact-input.sh FULL_SOURCE_COMMIT`
with the provisioned dependency cache. The audit checks the type of the
argument-free theorem and the kernel axioms of the prime estimate, zero
exclusion and RH. A successful work record identifies its source revision,
compiler, module hashes and axiom reports.
