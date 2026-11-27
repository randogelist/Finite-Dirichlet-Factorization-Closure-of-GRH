import Mathlib

/-!
The native fourth-power block argument. A signed estimate on successive
fourth powers at m and 2m telescopes to a bound on the whole fourth-power
sequence. The uniform estimate and convergence of the normalized tail
are explicit hypotheses.
-/

open Filter
open scoped Topology

namespace RHNative

/-- The factorial term in the exact cyclotomic identity. -/
noncomputable def factorialSlack (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - (n : ℝ) * Real.log n + n

theorem factorialSlack_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ factorialSlack n := by
  have hreal : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog := Real.log_nonneg hreal
  have hpi := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
  have hs := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hn)
  unfold factorialSlack
  linarith

/-- For the cyclotomic weight this is the signed, normalized tail at m^4.
Its difference at m and 2m is the corresponding finite block discrepancy. -/
noncomputable def fourthTail (weight : ℕ → ℝ) (m : ℕ) : ℝ :=
  (Real.eulerMascheroniConstant * (m : ℝ)^4 +
    factorialSlack (m^4) - weight (m^4)) / (m : ℝ)^4

/-- The factor 3/4 exactly matches the decrease in the majorant under doubling. -/
theorem tail_le_of_doubling (T : ℕ → ℝ) (hzero : Tendsto T atTop (𝓝 0))
    (hblock : ∀ n : ℕ, 2 ≤ n → T n - T (2*n) ≤ (3/4 : ℝ)/(n : ℝ)^2)
    {m : ℕ} (hm : 2 ≤ m) : T m ≤ 1/(m : ℝ)^2 := by
  let a (j : ℕ) : ℕ := 2^j * m
  have hstart : a 0 = m := by simp [a]
  have hnext (j : ℕ) : a (j+1) = 2 * a j := by
    simp only [a, pow_succ] <;> ring
  have hlarge (j : ℕ) : j + 2 ≤ a j := by
    induction j with
    | zero => simpa [a] using hm
    | succ j ih => rw [hnext]; omega
  have htop : Tendsto a atTop atTop := tendsto_atTop.2 fun k =>
    (eventually_ge_atTop k).mono fun j hj => by have h := hlarge j; omega
  have hmp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsum (j : ℕ) :
      T m - T (a j) ≤ 1/(m : ℝ)^2 - 1/(a j : ℝ)^2 := by
    induction j with
    | zero => simp [hstart]
    | succ j ih =>
      have hj : 2 ≤ a j := by have h := hlarge j; omega
      have hp : 0 < (a j : ℝ) := by exact_mod_cast (show 0 < a j by omega)
      simp only [Nat.succ_eq_add_one, hnext]
      calc
        T m - T (2*a j) = (T m - T (a j)) + (T (a j) - T (2*a j)) := by ring
        _ ≤ (1/(m : ℝ)^2 - 1/(a j : ℝ)^2) + (3/4 : ℝ)/(a j : ℝ)^2 :=
          add_le_add ih (hblock (a j) hj)
        _ = 1/(m : ℝ)^2 - 1/((2 * a j : ℕ) : ℝ)^2 := by
          push_cast
          field_simp [hmp.ne', hp.ne'] <;> ring
  have hlim : Tendsto (fun j => T m - T (a j)) atTop (𝓝 (T m - 0)) :=
    tendsto_const_nhds.sub (hzero.comp htop)
  have hle (j : ℕ) : T m - T (a j) ≤ 1/(m : ℝ)^2 :=
    (hsum j).trans (sub_le_self _ (by positivity))
  simpa only [sub_zero] using le_of_tendsto' hlim hle

/-- Native block-to-fourth-power arithmetic. All outputs refer to the
same weight as the concrete tail and the one-sided doubling estimate. -/
theorem fourthPowerLowerBound_of_blocks (weight : ℕ → ℝ)
    (hzero : Tendsto (fourthTail weight) atTop (𝓝 0))
    (hblock : ∀ n : ℕ, 2 ≤ n →
      fourthTail weight n - fourthTail weight (2*n) ≤ Real.log 2 / (n : ℝ)^2)
    {m : ℕ} (hm : 2 ≤ m) :
    Real.eulerMascheroniConstant * (m : ℝ)^4 - (m : ℝ)^2 ≤ weight (m^4) := by
  have hcut : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  have htail := tail_le_of_doubling (fourthTail weight) hzero
    (fun n hn => (hblock n hn).trans (div_le_div_of_nonneg_right hcut (sq_nonneg _))) hm
  have hnat : 0 < m := by omega
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hnat
  unfold fourthTail at htail
  have h := (div_le_iff₀ (show 0 < (m : ℝ)^4 by positivity)).mp htail
  have hscale : 1 / (m : ℝ)^2 * (m : ℝ)^4 = (m : ℝ)^2 := by
    field_simp [hpos.ne'] <;> ring
  rw [hscale] at h
  linarith [factorialSlack_nonneg (pow_pos hnat 4)]

end RHNative
