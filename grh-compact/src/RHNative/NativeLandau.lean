import Formalism.ZetaNonvanishing.ZetaLandau
import RHNative.FourthPower
import RHNative.ZeroExclusion

/-! The one-sided Mellin criterion applied to the centered cyclotomic primitive. -/

noncomputable section

namespace RHNative

/-- The original Mellin theorem uses the opposite sign for the centered sum.
For every positive index in the floor cutoff the positive part equals its argument. -/
theorem Gz_eq_neg_primePrimitive {x : ℝ} (hx : 0 ≤ x) :
    Formalism.Gz x = -primePrimitive (1 + Real.eulerMascheroniConstant) x := by
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.range (⌊x⌋₊ + 1) := by
    intro n hn
    simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
    omega
  have hsum : Formalism.Sz x = ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
      ArithmeticFunction.vonMangoldt n * max 0 (x / (n : ℝ) - 1) := by
    calc
      Formalism.Sz x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n * max 0 (x / (n : ℝ) - 1) := by
        unfold Formalism.Sz
        apply Finset.sum_congr rfl
        intro n hn
        obtain ⟨hn1, hnf⟩ := Finset.mem_Icc.mp hn
        have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hnx := (Nat.cast_le.mpr hnf : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)
        have hquot : (1 : ℝ) ≤ x / n := (le_div_iff₀ hnpos).mpr (by simpa using hnx)
        rw [max_eq_right (sub_nonneg.mpr hquot)]
      _ = _ := by
        apply Finset.sum_subset hsub
        intro n hn hnot
        simp only [Finset.mem_range] at hn
        simp only [Finset.mem_Icc] at hnot
        have hn0 : n = 0 := by omega
        simp [hn0]
  unfold Formalism.Gz primePrimitive finitePrimePrimitive
  rw [hsum]
  ring

/-- A signed lower bound on the actual fourth-power primitive excludes all
zeta zeros to the right of one half. The original zeta Landau theorem
provides its Mellin transform and analytic continuation. -/
theorem zeroFreeRightStrip_of_primePrimitiveLower (D : ℝ) (hD : 0 ≤ D)
    (hp : ∀ m : ℕ, 2 ≤ m → -(D*(m:ℝ)^2) ≤
      primePrimitive (1 + Real.eulerMascheroniConstant) ((m:ℝ)^4)) :
    ZetaZeroFreeRightStrip := by
  have hG : ∀ x : ℝ, 16 ≤ x → (1 : ℝ) * Formalism.Gz x ≤ (4*D+225)*x^(1/2 : ℝ) := by
    intro x hx
    rw [one_mul, Gz_eq_neg_primePrimitive (x := x) (by linarith), ← Real.sqrt_eq_rpow]
    linarith only [primePrimitive_sqrt_lower_of_fourthPower _ D hD hp hx]
  have hzero := Formalism.zetaLandau 1 (Or.inl rfl) (1/2) (by norm_num) (by norm_num)
    ⟨4*D+225, 16, hG⟩
  intro s hhalf _
  exact hzero s hhalf

theorem riemannHypothesis_of_primePrimitiveLower (D : ℝ) (hD : 0 ≤ D)
    (hp : ∀ m : ℕ, 2 ≤ m → -(D*(m:ℝ)^2) ≤
      primePrimitive (1 + Real.eulerMascheroniConstant) ((m:ℝ)^4)) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_zeroFreeRightStrip (zeroFreeRightStrip_of_primePrimitiveLower D hD hp)

end RHNative
