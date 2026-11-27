import RHNative.BlockPrime

/-! The signed integral on the fourth-power interval is the finite arithmetic discrepancy. -/

noncomputable section
open Finset MeasureTheory

namespace RHNative

private theorem chebyshevStep_integral (n : ℕ) (hn : 0 < n) :
    IntervalIntegrable (fun t : ℝ => (t - Chebyshev.psi t) / t^2)
      volume (n : ℝ) ((n : ℝ) + 1) ∧
    (∫ t in (n : ℝ)..((n : ℝ) + 1), (t - Chebyshev.psi t) / t^2) = chebyshevStep n := by
  let g : ℝ → ℝ := fun t => (t - Chebyshev.psi n) / t^2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hab : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hpos {t : ℝ} (ht : t ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1)) : 0 < t := by
    rw [Set.uIcc_of_le hab] at ht
    exact hn'.trans_le ht.1
  have hg : IntervalIntegrable g volume (n : ℝ) ((n : ℝ) + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht0 := (hpos ht).ne'
    exact ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.pow 2)
      (pow_ne_zero _ ht0)).continuousWithinAt
  have heq : Set.EqOn g (fun t => (t - Chebyshev.psi t) / t^2)
      (Set.uIoo (n : ℝ) ((n : ℝ) + 1)) := by
    intro t ht
    rw [Set.uIoo_of_le hab] at ht
    have hfloor := Nat.floor_eq_on_Ico n t ⟨ht.1.le, ht.2⟩
    simp only [g, Chebyshev.psi, hfloor, Nat.floor_natCast]
  have hder : ∀ t ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1),
      HasDerivAt (fun x : ℝ => Real.log x + Chebyshev.psi n / x) (g t) t := by
    intro t ht
    have ht0 := (hpos ht).ne'
    have hd := (Real.hasDerivAt_log ht0).add
      ((hasDerivAt_const t (Chebyshev.psi n)).fun_div (hasDerivAt_id' t) ht0)
    refine hd.congr_deriv ?_
    change t⁻¹ + (0 * t - Chebyshev.psi n * 1) / t^2 = (t - Chebyshev.psi n) / t^2
    field_simp [ht0] <;> ring
  refine ⟨hg.congr_uIoo heq, ?_⟩
  calc
    _ = ∫ t in (n : ℝ)..((n : ℝ) + 1), g t := (intervalIntegral.integral_congr_uIoo heq).symm
    _ = (Real.log ((n : ℝ) + 1) + Chebyshev.psi n / ((n : ℝ) + 1)) -
        (Real.log n + Chebyshev.psi n / n) := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hg
    _ = chebyshevStep n := by
      unfold chebyshevStep
      field_simp [hn'.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)] <;> ring

theorem integral_eq_primeBlock {m : ℕ} (hm : 0 < m) :
    (∫ t in (m : ℝ)^4..(2 * (m : ℝ))^4, (t - Chebyshev.psi t) / t^2) = primeBlock m := by
  have hle : m^4 ≤ (2*m)^4 := Nat.pow_le_pow_left (by omega) 4
  have hn {k : ℕ} (hk : m^4 ≤ k) : 0 < k := (pow_pos hm 4).trans_le hk
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (f := fun t : ℝ => (t - Chebyshev.psi t) / t^2) (a := fun n : ℕ => (n : ℝ))
    hle (fun k hk => by simpa only [Nat.cast_add, Nat.cast_one] using
      (chebyshevStep_integral k (hn hk.1)).1)
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hsum
  rw [← hsum, primeBlock_eq_sum_steps hm]
  exact sum_congr rfl fun k hk => (chebyshevStep_integral k (hn (Finset.mem_Ico.mp hk).1)).2

end RHNative
