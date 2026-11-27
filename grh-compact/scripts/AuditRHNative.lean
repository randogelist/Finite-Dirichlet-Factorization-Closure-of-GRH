import RHNative

open Filter
open scoped Topology

example : Tendsto (RHNative.fourthTail RHNative.W) atTop (𝓝 0) :=
  RHNative.fourthTail_tendsto_zero

example :
    (∀ m : ℕ, 2 ≤ m → RHNative.primeBlock m ≤ Real.log 2 / (m : ℝ)^2) →
    ∀ m : ℕ, 2 ≤ m →
      Real.eulerMascheroniConstant * (m : ℝ)^4 - (m : ℝ)^2 ≤ RHNative.W (m^4) :=
  RHNative.fourthPowerWindowBudget

example :
    (∀ m : ℕ, 2 ≤ m →
      Real.eulerMascheroniConstant * (m : ℝ)^4 - (m : ℝ)^2 ≤ RHNative.W (m^4)) →
    _root_.RiemannHypothesis :=
  RHNative.riemannHypothesis_of_fourthPower

example :
    (∀ m : ℕ, 2 ≤ m → RHNative.primeBlock m ≤ Real.log 2 / (m : ℝ)^2) →
    _root_.RiemannHypothesis :=
  RHNative.riemannHypothesis_of_primeWindow

#print axioms RHNative.primeWindowBound_iff_integral
#print axioms RHNative.fourthTail_tendsto_zero
#print axioms RHNative.fourthPowerWindowBudget
#print axioms RHNative.riemannHypothesis_of_fourthPower
#print axioms RHNative.riemannHypothesis_of_primeWindow
