import RHNative.Arithmetic
import RHNative.Blocks

/-! The finite prime sums corresponding to the block criterion. -/

noncomputable section

open Finset ArithmeticFunction Filter
open scoped Topology

namespace RHNative

/-- A finite form of the primitive of (t - ψ(t))/t², evaluated at N ≥ 1. -/
def finiteChebyshevPrimitive (N : ℕ) : ℝ :=
  Real.log N + Chebyshev.psi N / (N : ℝ) - ∑ n ∈ Ioc 0 N, Λ n / (n : ℝ)

/-- The signed discrepancy between the endpoints m⁴ and (2m)⁴. -/
def primeBlock (m : ℕ) : ℝ :=
  finiteChebyshevPrimitive ((2 * m)^4) - finiteChebyshevPrimitive (m^4)

/-- The exact one-integer increment. The two copies of Λ(N+1)/(N+1) cancel. -/
def chebyshevStep (N : ℕ) : ℝ :=
  Real.log ((N : ℝ) + 1) - Real.log N - Chebyshev.psi N / ((N : ℝ) * (N + 1))

theorem finiteChebyshevPrimitive_succ_sub {N : ℕ} (hN : 0 < N) :
    finiteChebyshevPrimitive (N+1) - finiteChebyshevPrimitive N = chebyshevStep N := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hr : (N : ℝ) + 1 ≠ 0 := by positivity
  simp only [finiteChebyshevPrimitive, chebyshevStep, Chebyshev.psi, Nat.floor_natCast]
  simp only [sum_Ioc_succ_top (Nat.zero_le N), Nat.cast_add, Nat.cast_one]
  field_simp [hn.ne', hr] <;> ring

theorem primeBlock_eq_sum_steps {m : ℕ} (hm : 0 < m) :
    primeBlock m = ∑ n ∈ Ico (m^4) ((2*m)^4), chebyshevStep n := by
  have hend : m^4 ≤ (2*m)^4 := Nat.pow_le_pow_left (by omega) 4
  unfold primeBlock
  calc
    _ = ∑ n ∈ Ico (m^4) ((2*m)^4),
        (finiteChebyshevPrimitive (n+1) - finiteChebyshevPrimitive n) :=
      (Finset.sum_Ico_sub finiteChebyshevPrimitive hend).symm
    _ = _ := by
      refine sum_congr rfl fun n hn => ?_
      exact finiteChebyshevPrimitive_succ_sub ((pow_pos hm 4).trans_le (mem_Ico.mp hn).1)

theorem fourthTail_eq_finiteChebyshevPrimitive {m : ℕ} (hm : 0 < m) :
    fourthTail W m = Real.eulerMascheroniConstant + 1 - finiteChebyshevPrimitive (m^4) := by
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  simp only [fourthTail, factorialSlack, W_eq_log_factorial, finiteChebyshevPrimitive, Nat.cast_pow]
  field_simp [hpos.ne'] <;> ring

theorem primeBlock_eq_tail_difference {m : ℕ} (hm : 0 < m) :
    primeBlock m = fourthTail W m - fourthTail W (2 * m) := by
  rw [fourthTail_eq_finiteChebyshevPrimitive hm,
    fourthTail_eq_finiteChebyshevPrimitive (m := 2 * m) (by omega)]
  unfold primeBlock
  ring

/-- Reduction for the actual cyclotomic weight, with the finite prime estimate
and the main-term limit as explicit inputs. -/
theorem W_lowerBound_of_primeBlocks
    (hmean : Tendsto (fun m : ℕ => finiteChebyshevPrimitive (m^4)) atTop
      (𝓝 (Real.eulerMascheroniConstant + 1)))
    (hblock : ∀ n : ℕ, 2 ≤ n → primeBlock n ≤ Real.log 2 / (n : ℝ)^2)
    {m : ℕ} (hm : 2 ≤ m) :
    Real.eulerMascheroniConstant * (m : ℝ)^4 - (m : ℝ)^2 ≤ W (m^4) := by
  apply fourthPowerLowerBound_of_blocks W ?_ ?_ hm
  · have ht : Tendsto (fun n : ℕ => (Real.eulerMascheroniConstant + 1) -
        finiteChebyshevPrimitive (n^4)) atTop
        (𝓝 ((Real.eulerMascheroniConstant + 1) - (Real.eulerMascheroniConstant + 1))) :=
      tendsto_const_nhds.sub hmean
    simp only [sub_self] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (fourthTail_eq_finiteChebyshevPrimitive (m := n) (by omega)).symm
  · intro n hn
    rw [← primeBlock_eq_tail_difference (m := n) (by omega)]
    exact hblock n hn

end RHNative
