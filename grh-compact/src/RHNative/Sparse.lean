import RHNative.Arithmetic
import RHNative.Blocks
import RHNative.FourthPower

/-! Transfer the literal fourth-power inequality for W to the sparse primitive estimate. -/

noncomputable section

open Finset ArithmeticFunction Filter
open scoped Topology

namespace RHNative

def FourthPowerBound : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    Real.eulerMascheroniConstant * (m : ℝ)^4 - (m : ℝ)^2 ≤ W (m^4)

theorem W_centered_at_integer (n : ℕ) :
    W n - Real.eulerMascheroniConstant * n =
      primePrimitive (1 + Real.eulerMascheroniConstant) n + factorialSlack n := by
  have hs : (∑ d ∈ Icc 1 n, Λ d * max 0 ((n : ℝ) / d - 1)) =
      ∑ d ∈ range (n+1), Λ d * max 0 ((n : ℝ) / d - 1) := by
    apply sum_subset
    · intro d hd
      exact mem_range.mpr (by have := (mem_Icc.mp hd).2; omega)
    · intro d hd hnot
      have hdle := mem_range.mp hd
      simp only [mem_Icc] at hnot
      have : d = 0 := by omega
      subst d
      simp
  rw [W_eq_log_factorial_sub_sum, hs, primePrimitive, Nat.floor_natCast,
    finitePrimePrimitive, factorialSlack]
  ring

/-- Integral-comparison upper bound for the logarithmic factorial remainder. -/
theorem factorialSlack_le (n : ℕ) : factorialSlack n ≤ 1 + Real.log n := by
  induction n with
  | zero => simp [factorialSlack]
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      norm_num [factorialSlack]
    have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hs : 0 < (n : ℝ) + 1 := by linarith
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hs hn)
    rw [Real.log_div hs.ne' hn.ne'] at hlog
    have h := mul_le_mul_of_nonneg_left hlog hs.le
    have hunit : ((n : ℝ)+1) * (1 - (((n : ℝ)+1)/(n : ℝ))⁻¹) = 1 := by
      rw [inv_div]
      field_simp [hs.ne'] <;> ring
    rw [hunit] at h
    unfold factorialSlack at ih ⊢
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    nlinarith only [h, ih]

theorem primePrimitive_lower_at_fourth (hA : FourthPowerBound) {m : ℕ} (hm : 2 ≤ m) :
    -(5*(m : ℝ)^2) ≤ primePrimitive (1 + Real.eulerMascheroniConstant) ((m : ℝ)^4) := by
  have h := W_centered_at_integer (m^4)
  have hslack := factorialSlack_le (m^4)
  rw [Nat.cast_pow, Real.log_pow] at hslack
  rw [Nat.cast_pow] at h
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < (m : ℝ))
  have hm2 := mul_nonneg (by linarith : 0 ≤ (m : ℝ)) (sub_nonneg.mpr hm1)
  have ha := hA m hm
  norm_num only [Nat.cast_ofNat] at hslack
  nlinarith only [h, ha, hslack, hlog, hm2]

end RHNative
