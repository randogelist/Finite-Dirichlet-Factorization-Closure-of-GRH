import Mathlib

/-! The finite cyclotomic weight and its exact factorial decomposition. -/

noncomputable section

open Finset ArithmeticFunction

namespace RHNative

def W (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 2 N, Real.log (Polynomial.eval 1 (Polynomial.cyclotomic n ℝ)) *
    (1 - Int.fract ((N : ℝ) / n))

theorem log_cyclotomic_one_eq_vonMangoldt {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Polynomial.eval 1 (Polynomial.cyclotomic n ℝ)) = Λ n := by
  by_cases h : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
    cases k with
    | zero => omega
    | succ k =>
      letI : Fact p.Prime := ⟨hp⟩
      rw [Polynomial.eval_one_cyclotomic_prime_pow,
        vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime hp]
  · have heval : Polynomial.eval 1 (Polynomial.cyclotomic n ℝ) = 1 := by
      apply Polynomial.eval_one_cyclotomic_not_prime_pow
      intro p hp k hkn
      cases k with
      | zero =>
        have h1 : 1 = n := by simpa using hkn
        omega
      | succ k => exact h ((isPrimePow_nat_iff n).mpr ⟨p, k + 1, hp, Nat.succ_pos k, hkn⟩)
    rw [heval, Real.log_one, vonMangoldt_eq_zero_iff.mpr h]

theorem W_eq_vonMangoldt (N : ℕ) :
    W N = ∑ n ∈ Ioc 0 N, Λ n * (1 - Int.fract ((N : ℝ) / n)) := by
  unfold W
  calc
    _ = ∑ n ∈ Icc 2 N, Λ n * (1 - Int.fract ((N : ℝ) / n)) := by
      refine sum_congr rfl fun n hn => ?_
      rw [log_cyclotomic_one_eq_vonMangoldt (mem_Icc.mp hn).1]
    _ = _ := by
      apply sum_subset
      · intro n hn
        obtain ⟨hl, hu⟩ := mem_Icc.mp hn
        exact mem_Ioc.mpr ⟨by omega, hu⟩
      · intro n hn hnot
        simp only [mem_Ioc] at hn
        simp only [mem_Icc] at hnot
        have heq : n = 1 := by omega
        subst n
        simp

theorem log_factorial_eq_vonMangoldt_floor (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (R := ℝ) Λ N, vonMangoldt_mul_zeta]
  simp only [ArithmeticFunction.log_apply]
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le k), ← ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring

theorem fract_nat_div_eq (N n : ℕ) :
    Int.fract ((N : ℝ) / n) = (N : ℝ) / n - ((N / n : ℕ) : ℝ) := by
  rw [Int.fract, ← natCast_floor_eq_intCast_floor (show 0 ≤ (N : ℝ) / n by positivity),
    Nat.floor_div_natCast, Nat.floor_natCast]

theorem W_eq_log_factorial (N : ℕ) :
    W N = Real.log (N.factorial : ℝ) + Chebyshev.psi N -
      (N : ℝ) * ∑ n ∈ Ioc 0 N, Λ n / (n : ℝ) := by
  rw [W_eq_vonMangoldt, log_factorial_eq_vonMangoldt_floor, Chebyshev.psi,
    Nat.floor_natCast, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [fract_nat_div_eq]
  simp only [div_eq_mul_inv]
  ring

theorem W_eq_log_factorial_sub_sum (N : ℕ) :
    W N = Real.log (N.factorial : ℝ) -
      ∑ n ∈ Icc 1 N, Λ n * max 0 ((N : ℝ) / n - 1) := by
  have hsum : ∑ n ∈ Ioc 0 N, Λ n * max 0 ((N : ℝ) / n - 1) =
      (N : ℝ) * (∑ n ∈ Ioc 0 N, Λ n / (n : ℝ)) - Chebyshev.psi N := by
    rw [Chebyshev.psi, Nat.floor_natCast, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hpos, hle⟩ := mem_Ioc.mp hn
    have hpos' : 0 < (n : ℝ) := by exact_mod_cast hpos
    have hle' : (n : ℝ) ≤ N := by exact_mod_cast hle
    have hquot : 1 ≤ (N : ℝ) / n := (le_div_iff₀ hpos').mpr (by simpa using hle')
    rw [max_eq_right (sub_nonneg.mpr hquot)]
    simp only [div_eq_mul_inv]
    ring
  rw [W_eq_log_factorial, show Icc 1 N = Ioc 0 N from Finset.Icc_succ_left_eq_Ioc _ _, hsum]
  ring

end RHNative
