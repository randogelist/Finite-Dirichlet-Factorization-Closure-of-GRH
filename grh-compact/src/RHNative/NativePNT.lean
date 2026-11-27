import Formalism.ZeroFreeRegion.LogDerivRegion
import RHNative.BlockPrime

/-! Classical zero-free-region PNT supplies the normalization of the cyclotomic tail. -/

noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology

namespace RHNative

theorem fourthTail_eq_normalizedGz (m : ℕ) :
    fourthTail W m = Formalism.Gz ((m : ℝ)^4) / (m : ℝ)^4 := by
  have hs (N : ℕ) : Formalism.Sz (N : ℝ) =
      ∑ n ∈ Icc 1 N, Λ n * max 0 ((N : ℝ) / n - 1) := by
    rw [Formalism.Sz, Nat.floor_natCast]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hnp, hnN⟩ := mem_Icc.mp hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hle : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have hquot : (1 : ℝ) ≤ N / (n : ℝ) := (le_div_iff₀ hpos).mpr (by simpa using hle)
    rw [max_eq_right (sub_nonneg.mpr hquot)]
  have hnat (N : ℕ) : Real.eulerMascheroniConstant * (N : ℝ) + factorialSlack N - W N =
      Formalism.Gz (N : ℝ) := by
    rw [factorialSlack, W_eq_log_factorial_sub_sum, Formalism.Gz, hs N]
    ring
  have hcast : ((m ^ 4 : ℕ) : ℝ) = (m : ℝ) ^ (4 : ℕ) :=
    Nat.cast_pow m 4
  unfold fourthTail
  rw [← hcast, hnat (m ^ 4)]

theorem normalizedGz_tendsto_zero :
    Tendsto (fun x : ℝ => Formalism.Gz x / x) atTop (𝓝 0) := by
  obtain ⟨c, K, hc, herr⟩ := Formalism.ZF.gzPNT
  have htop := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hexp : Tendsto (fun x : ℝ => Real.exp (-c * Real.sqrt (Real.log x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (htop.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have hmajor : Tendsto (fun x : ℝ => K * Real.exp (-c * Real.sqrt (Real.log x))) atTop
      (𝓝 0) := by simpa only [mul_zero] using hexp.const_mul K
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ hmajor
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hxpos : 0 < x := by linarith
  rw [abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos]
  calc
    |Formalism.Gz x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)) := herr x hx
    _ = _ := by ring

theorem fourthTail_tendsto_zero :
    Tendsto (fourthTail W) atTop (𝓝 0) := by
  have hfour : Tendsto (fun m : ℕ => (m : ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact (normalizedGz_tendsto_zero.comp hfour).congr fun m => (fourthTail_eq_normalizedGz m).symm

theorem W_lowerBound_of_primeBlock (hblock : ∀ m : ℕ, 2 ≤ m →
    primeBlock m ≤ Real.log 2 / (m : ℝ)^2) {m : ℕ} (hm : 2 ≤ m) :
    Real.eulerMascheroniConstant * (m : ℝ)^4 - (m : ℝ)^2 ≤ W (m^4) := by
  apply fourthPowerLowerBound_of_blocks W fourthTail_tendsto_zero _ hm
  intro k hk
  rw [← primeBlock_eq_tail_difference (by omega : 0 < k)]
  exact hblock k hk

end RHNative
