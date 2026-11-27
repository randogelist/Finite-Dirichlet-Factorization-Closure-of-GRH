import RHNative.NativePNT
import RHNative.NativeLandau
import RHNative.Sparse
import RHNative.PrimeIntegral

/-! The conductor-one chain for the literal cyclotomic sum. The signed prime-window
estimate is the arithmetic statement to instantiate. -/

noncomputable section
namespace RHNative

/-- One-sided cancellation between m⁴ and (2m)⁴, with the constant needed by
the telescoping argument. -/
def PrimeWindowBound : Prop :=
  ∀ m : ℕ, 2 ≤ m → primeBlock m ≤ Real.log 2 / (m : ℝ)^2

theorem primeWindowBound_iff_integral : PrimeWindowBound ↔
    ∀ m : ℕ, 2 ≤ m →
      (∫ t in (m : ℝ)^4..(2 * (m : ℝ))^4, (t - Chebyshev.psi t) / t^2) ≤
        Real.log 2 / (m : ℝ)^2 := by
  constructor
  · intro h m hm
    rw [integral_eq_primeBlock (by omega : 0 < m)]
    exact h m hm
  · intro h m hm
    rw [← integral_eq_primeBlock (by omega : 0 < m)]
    exact h m hm

theorem fourthPowerWindowBudget (h : PrimeWindowBound) : FourthPowerBound :=
  fun _ hm => W_lowerBound_of_primeBlock h hm

/-- The fourth-power inequality alone gives the conductor-one zeta zero exclusion. -/
theorem riemannHypothesis_of_fourthPower (h : FourthPowerBound) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_primePrimitiveLower 5 (by norm_num)
    (fun _ hm => primePrimitive_lower_at_fourth h hm)

theorem riemannHypothesis_of_primeWindow (h : PrimeWindowBound) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_fourthPower (fourthPowerWindowBudget h)

end RHNative
