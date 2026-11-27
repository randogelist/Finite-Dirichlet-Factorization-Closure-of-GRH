-- Adapted for the Lean 4.33.0 and Mathlib source port.
import New.RealPlace.ComplexShells

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Band limits and energy bound for cut Bessel function at a real place. -/


open Matrix MeasureTheory Measure Fintype Real ENNReal InnerProductSpace Finset IsCutBessel Function
  Norms.L2Operator Level Gauge
variable {𝔰 : Shape} {s I} [Fintype I] {rep ρ b n} {F W : C(𝔰.G₁, EuclideanSpace ℂ I)}
  (hF : IsCutBessel F rep ρ s b W n) {p}

variable (F) in
/-- The vector Ξ(p) = ω(p)J_F(γ_p) (`normCorrelation`), with γ_p = w_{(p₁,…,p_ϱ)}·w_ϱ(p_n/min(1,
|p_n|)), n = ϱ+1, and w_ϱ the boost `cellChart`. -/
noncomputable def sieveVector p := normCorrelation (cellChart 𝔰 𝔰.ϱ (p 𝔰.ϱ)) F p

include hF
attribute [local simp] weylRatio ContinuousLinearMap.inner_map_map_of_mem_unitary upperPairing
  Unitary.map_mem cellDensity sqrt_eq_zero' abs_of_pos normCorrelation embedH_mem_floorGroup
  cellChart_mem weylElem_mul_left_comm

/-- If F satisfies `IsCutBessel`, the normalised Bessel integral Ξ(p) = `sieveVector` F p is a
continuous function of p. -/
lemma IsCutBessel.continuous_sieveVector : Continuous (sieveVector F) := .of_at fun p ↦ by
  choose L _ a _ using hF.exists_gauge_isHead _ p p 0
  refine have : Continuous fun c : (_ → ℂˣ) × 𝔰.G₁ ↦ cellChart 𝔰 𝔰.ϱ (c.1 𝔰.ϱ) :=
      continuous_U_iff_matrix.2 (.congr ?_ fun _ ↦ by simp [cellChart, field]; rfl); .smul
      (M := ℝ) ?_ (((PiLp.continuous_toLp ..).comp_continuousOn (continuousOn_pi.2 fun i ↦
      continuousOn_integral_of_compact_support (hF.gauge (by grind : _ ≤ L + 1)
    ).isCompact_hasMatSize ?_ fun c y m ↦ not_imp_comm.1 fun n ↦
      hasMatSize_of_ne_zero _ hF.isCut_complexLevel m cellChart_mem (n <| · ▸ by simp) (n <|
    · ▸ by simp))).continuousAt ((Set.finite_Iic _).eventually_all.2 fun i l ↦ (ContinuousAt.norm
    ?_).eventually_le_const ((a i l).trans_lt (by simp)))) <;> fun_prop (disch := simp [ne_of_gt])

private noncomputable def cutBandForm (i : ℕ) (p q : ℕ → ℂˣ) : ℂ :=
  if i ≤ 𝔰.ϱ then hF.formConst * hF.complexLevel.floorForm i p q F 1
  else ⟪sieveVector F p, sieveVector F q⟫_ℂ

set_option maxHeartbeats 16000000 in
private lemma cutBandStep [Nonempty I] (i : ℕ) (p q : ℕ → ℂˣ) (ξ : ℂ) (hi : i ≤ 𝔰.ϱ) :
    let f (c : ℂ) := wave (ξ * c) *
      cutBandForm hF (i + 1) (update p i (unitOrOne c)) (update q i (unitOrOne c))
    Integrable f ∧ (ξ = 0 → ∫ c, f c = cutBandForm hF i p q) ∧
      (IsUnit ξ → ‖∫ c, f c‖ ≤ 𝔰.bandConst * b ^ (2000 * 𝔰.n ^ 9) *
        dampedPower (𝔰.k - 𝔰.n ^ 7) ‖ξ‖⁻¹ * (headWeight (𝔰.n ^ 6) i p * headWeight (𝔰.n ^ 6) i q)) := by
  dsimp only [cutBandForm]
  have c := hF.isCut_complexLevel
  let Γ : Gauge hF.complexLevel := hF.gauge (le_refl ρ)
  have B := hF.isBesselFunction .cut
  have hk := hF.k_eq
  obtain ⟨⟨hrZero, hrTop⟩, v, _, _⟩ := hF.haarRatio_spec
  obtain ⟨L, hL, hp, hq, _⟩ := hF.exists_gauge_isHead 𝔰.ϱ p q 0
  refine And.imp_right (fun e ↦ ⟨(e.trans <| by simp [·, hi, Pi.one_def]), ((congrArg _ e).trans_le <|
    hF.norm_floorForm_le (j := i) (p := p) (q := q) hi ·.unit (by simp) (·.formModulus_sq_le_of_char c hi · ⟨⟩
    fun _ _ ↦ rfl))⟩) ?_
  obtain h | rfl := hi.lt_or_eq
  simpa [h, Nat.succ_le_of_lt h] using Γ.integral_floorForm_succ c ⟨i, h⟩ _ ξ (hF.lintegral_formMajorant_ne_top hi)
  -- the top floor is the integral of the products of two vectors with one last entry
  refine integral_succ_floor_eq Γ c 𝔰.top ξ (hF.lintegral_formMajorant_ne_top hi)
    (hF.complexLevel.measureH_spec.1.mono unitriGroup_inf_floorGroup_last.ge) (by simp)
    ((if_neg (by simp)).trans (if_pos rfl)) (Place.ae_isUnit.mono fun
      | _, ⟨z, rfl⟩ => ?_)
  by_cases! hl : ‖z.1‖ ≤ 1; simp [sieveVector, *]
  erw [← stackMeasure_top, (by simp [descConv_add] : _ ∗ₘ _ = hF.complexLevel.groupMeasure), v]
  simp [sieveVector, inner_besselCorrelation _ c F.2 hp hq, prod_smul_left,
    prod_smul_right, realFrameGram_cellChart hl,
    mul_left_comm _ (wave _), ← mul_assoc _ _ (integral ..)]
  rw [← (measurePreserving_prod_mul_swap ..).hasLaw.integral_comp (by fun_prop)]
  norm_cast; congr 3
  simp [headDensity, prod_range, ne_of_lt, ← toReal_rpow, ← one_div,
    ← sqrt_eq_rpow, mul_pow, posPart_def]; rw [toReal_ofReal (by positivity)]
  grind [formConst, toReal_ne_zero, Shape.openCellConst, 𝔰.openCellConst_pos, pow_right_comm]
  simp (disch := fun_prop) [formIntegrandOne, descConv, integral_map]
  simp [mul_assoc, weylElem_mul_left_comm, B.3]

set_option maxHeartbeats 16000000 in
private lemma cutBandTestIntegral [Nonempty I] (β : 𝔰.G₁ → ℂ)
    (hβ : Measurable β) (iβ : Integrable β)
    (hker : hF.complexLevel.IsPairingKernel 0 (translatePairing F W 1) 1) :
    ‖∫ x, β x * hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1 x‖ₑ ≤
      ∫⁻ z, ‖F z‖ₑ * ‖∫ x, β x • W (z * x)‖ₑ ∂hF.complexLevel.upperMeasure 0 := by
  let μ := hF.complexLevel.upperMeasure 0
  let K (x z : 𝔰.G₁) := β x * ⟪F z, W (z * x)⟫_ℂ
  obtain ⟨D, hD, hbound⟩ := hker.exists_lintegral_le 0
  have kBound (x : 𝔰.G₁) : (∫⁻ z, ‖⟪F z, W (z * x)⟫_ℂ‖ₑ ∂μ) ≤ D := by
    simpa only [translatePairing, mul_one, one_mul, μ] using hbound 1 x
  have hK : Integrable (uncurry K) (volume.prod μ) := by
    have hKm : Measurable (uncurry K) := by dsimp only [K, uncurry]; fun_prop
    refine ⟨hKm.aestronglyMeasurable, (lintegral_prod_le _).trans_lt ?_⟩
    change (∫⁻ x, ∫⁻ z, ‖β x * ⟪F z, W (z * x)⟫_ℂ‖ₑ ∂μ) < ⊤
    simp_rw [enorm_mul, lintegral_const_mul' _ _ enorm_ne_top]
    calc
      _ ≤ ∫⁻ x, ‖β x‖ₑ * D := lintegral_mono fun x ↦ mul_le_mul' le_rfl (kBound x)
      _ = _ := lintegral_mul_const' D _ hD.ne
      _ < ⊤ := ENNReal.mul_lt_top iβ.2 hD
  have hAvg (x : 𝔰.G₁) :
      β x * hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1 x = ∫ z, K x z ∂μ := by
    simp only [K, μ, upperPairing, translatePairing, mul_one, one_mul, integral_const_mul]
  have hW : IsBesselFunction rep W := hF.isBesselFunction .full
  calc
    _ = ‖∫ x, ∫ z, K x z ∂μ‖ₑ :=
      congrArg (fun a : ℂ ↦ ‖a‖ₑ) (integral_congr_ae (.of_forall hAvg))
    _ = ‖∫ z, ∫ x, K x z ∂μ‖ₑ := congrArg (fun a : ℂ ↦ ‖a‖ₑ) (integral_integral_swap hK)
    _ ≤ _ := (enorm_integral_le_lintegral_enorm _).trans <| lintegral_mono fun z ↦ by
      change ‖∫ x, β x * ⟪F z, W (z * x)⟫_ℂ‖ₑ ≤ _
      simp only [← inner_smul_right, integral_inner (hW.integrable_smul iβ z)]
      simpa only [enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] using
        nnnorm_inner_le_nnnorm (𝕜 := ℂ) (F z) (∫ x, β x • W (z * x))

set_option maxHeartbeats 16000000 in
private lemma cutBandSchurIntegral [Nonempty I] {deg : ℝ}
    (hS : SchurLe W (.ofReal deg⁻¹ * card I)) (β : 𝔰.G₁ → ℂ)
    (hβ : Measurable β) (iβ : Integrable β) :
    (∫⁻ z, ‖F z‖ₑ * ‖∫ x, β x • W (z * x)‖ₑ ∂hF.complexLevel.upperMeasure 0) ^ 2 ≤
      (hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I)) * ∫⁻ x, ‖β x‖ₑ ^ 2 := by
  let V (z : 𝔰.G₁) := ∫ x, β x • W (z * x)
  let P (z : 𝔰.G₁) := ‖F z‖ₑ * ‖V z‖ₑ
  have hm : Measurable V := by dsimp only [V]; fun_prop
  have hW : IsBesselFunction rep W := hF.isBesselFunction .full
  have hCut : IsBesselFunction rep F := hF.isBesselFunction .cut
  have hratio := hF.haarRatio_spec.2.2.1 P (by dsimp only [P]; fun_prop) (by
    intro u hu z
    dsimp only [P, V]
    rw [hCut.enorm_besselS_mul (mem_unitriGroup_of_mem_besselU hu),
      hW.enorm_integral_besselS_mul (mem_unitriGroup_of_mem_besselU hu)])
  have hCS : (∫⁻ z, P z ∂besselQuotMeasure) ^ 2 ≤
      (∫⁻ z, ‖F z‖ₑ ^ 2 ∂besselQuotMeasure) * ∫⁻ z, ‖V z‖ₑ ^ 2 ∂besselQuotMeasure :=
    sq_lintegral_le (by fun_prop) (by fun_prop) fun z ↦ (mul_pow (‖F z‖ₑ) (‖V z‖ₑ) 2).le
  change (∫⁻ z, P z ∂hF.complexLevel.upperMeasure 0) ^ 2 ≤ _
  rw [hratio, mul_pow]
  calc
    _ ≤ hF.haarRatio ^ 2 * ((card I : ℝ≥0∞) *
            ((.ofReal deg⁻¹ * card I) * ∫⁻ x, ‖β x‖ₑ ^ 2)) :=
      mul_le_mul' le_rfl (hCS.trans (mul_le_mul' hF.lintegral_sq_cut_le (hS β iβ)))
    _ = _ := by ac_rfl

set_option maxHeartbeats 16000000 in
private lemma cutBandPairingIntegral [Nonempty I] {deg : ℝ}
    (hS : SchurLe W (.ofReal deg⁻¹ * card I)) :
    ∫⁻ x, ‖hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1 x‖ₑ ^ 2 ≤
      hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I) := by
  let δ := hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1
  have hW := hF.isBesselFunction .full
  have hk : hF.complexLevel.IsPairingKernel 0 (translatePairing F W 1) 1 := by
    simpa using hF.gauge.isPairingKernel_translatePairing (W' := ⇑W) hF.isCut_complexLevel
      ⟨hW.1, by simpa using hW.2⟩ 0 1 1
  have hδ : Measurable δ := by
    exact (hk.stronglyMeasurable_upperPairing (l := 0)).measurable.comp
      (measurable_const.prodMk measurable_id)
  obtain ⟨D, hD, hbound⟩ := hk.exists_lintegral_le 0
  have hδD (x : 𝔰.G₁) : ‖δ x‖ₑ ≤ D :=
    (enorm_integral_le_lintegral_enorm _).trans (hbound 1 x)
  apply lintegral_le_of_forall_fin_meas_le
  intro t ht hfin
  letI : IsFiniteMeasure (volume.restrict t) := isFiniteMeasure_restrict.2 hfin
  let β := t.indicator (star δ)
  have hβ : Measurable β := (continuous_star.measurable.comp hδ).indicator ht
  have hLp (q : ℝ≥0∞) : MemLp β q := (memLp_indicator_iff_restrict ht).2
    ((MemLp.of_enorm_bound hδ.aestronglyMeasurable hD.ne (.of_forall hδD)).star)
  have iβ := memLp_one_iff_integrable.1 (hLp 1)
  let A := ∫⁻ x, ‖β x‖ₑ ^ 2
  have hA : A = .ofReal (∫ x, ‖β x‖ ^ 2) := lintegral_enorm_sq iβ (hLp ⊤)
  have hcast (x : 𝔰.G₁) : Complex.ofRealLI (‖β x‖ ^ 2) = β x * δ x := by
    by_cases hx : x ∈ t <;> simp [β, hx, Complex.ofRealLI_apply, RCLike.conj_mul]
  have htest : A ≤ ‖∫ x, β x * δ x‖ₑ := by
    calc
      A = _ := hA
      _ ≤ ‖∫ x, ‖β x‖ ^ 2‖ₑ := Real.ofReal_le_enorm _
      _ = ‖∫ x, Complex.ofRealLI (‖β x‖ ^ 2)‖ₑ := by
        rw [LinearIsometry.integral_comp_comm, LinearIsometry.enorm_map]
      _ = _ := congrArg (fun a : ℂ ↦ ‖a‖ₑ) (integral_congr_ae (.of_forall hcast))
  have hb := htest.trans (cutBandTestIntegral hF β hβ iβ hk)
  have hsquare := (pow_le_pow_left' hb 2).trans (cutBandSchurIntegral hF hS β hβ iβ)
  have hle : A ≤ hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I) := by
    by_cases h0 : A = 0
    · rw [h0]; exact zero_le _
    · apply (ENNReal.mul_le_mul_iff_left h0 (hA.trans_ne ofReal_ne_top)).1
      simpa only [sq] using hsquare
  have hset : (∫⁻ x in t, ‖δ x‖ₑ ^ 2) ≤ ∫⁻ x in t, ‖β x‖ₑ ^ 2 :=
    setLIntegral_mono' ht fun x hx ↦ by simp [β, hx, enorm_eq_nnnorm]
  exact hset.trans ((lintegral_mono' restrict_le_self fun _ ↦ le_rfl).trans hle)

set_option maxHeartbeats 16000000 in
private lemma cutBandEnergy [Nonempty I] {deg : ℝ} (hd : 0 < deg)
    (hS : SchurLe W (.ofReal deg⁻¹ * card I))
    (hD : deg * 𝔰.bandConst ≤ b ^ (4 * 𝔰.r ^ 2)) (p q : ℕ → ℂˣ) :
    ‖(hF.formConst : ℂ) * hF.complexLevel.floorForm 0 p q F 1‖ ≤ (1 + b⁻¹ ^ 10) / deg := by
  let δ := hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1
  obtain ⟨c, Γ, ⟨_, _, a⟩, ⟨_, _, d⟩, hW, b2, _, B, _, v, H, l⟩ := hF.isCut_complexLevel, hF.gauge,
    hF.isCut_complexLevel.1.1, (hF.isBesselFunction .full).1, hF.isBesselFunction .full,
    hF.two_le_b, hF.k_eq, hF.isBesselFunction .cut, hF.haarRatio_spec
  have K {B} h := by simpa using Γ.isPairingKernel_translatePairing (W' := B) c h 0 1 1
  obtain ⟨k, V⟩ := K c.1, (⟨⟨by fun_prop, _,
    (norm_sub_le_of_le (a _) <| d ·)⟩, by
    intro u hu y; simp [hW.2 u hu, B.2 u hu, smul_sub]⟩ :
    Place.IsBessel (⇑F - ⇑W) 1)
  have hδ : ∫⁻ x, ‖δ x‖ₑ ^ 2 ≤ hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I) :=
    cutBandPairingIntegral hF hS
  have hpoint (x : 𝔰.G₁) :
      hF.complexLevel.formModulus 0 p q F x 1 ≤
        ‖δ x‖ₑ ^ 2 + 2 * hF.complexLevel.formMajorant 0 p q F (F - W) x := by
    simp [formModulus, formMajorant, descConv, ← formIntegrandOne_eq Γ c]
    grw [← k.enorm_upperPairing_le, ← (K V).enorm_upperPairing_le,
      Eq.trans (a := δ x) (by simp [δ])
        (integral_sub (k.integrable_upperMeasure 0 1 x) ((K V).integrable_upperMeasure 0 1 x)),
      ← toReal_le_toReal, toReal_add] <;> simp [formIntegrandOne, mul_ne_top]
    grw [← abs_norm_sub_norm_le, sq_abs, sub_sq]
    nlinarith
  have hb : 0 ≤ b := by linarith [b2]
  have hsmall := hF.formConst_mul_lintegral_le (j := 0) (p := p) (q := q)
    (hL := le_refl ρ) (t := 1) (f := hF.complexLevel.formMajorant 0 p q F (F - W))
    (Nat.zero_le _) V hF.lintegral_sq_sub_le (pow_nonneg (inv_nonneg.mpr hb) _)
    (by simp [Size.IsHead, Size.zero_one_mem_ofSize])
    (by simp [Size.IsHead, Size.zero_one_mem_ofSize])
    (fun {y} _ ↦ ⟨y⁻¹, by simp [hF.ten_le.trans']⟩)
    le_rfl le_rfl (by intro x ht; exact (lt_irrefl _ ht).elim)
  have hnum : 2 * (𝔰.bandConst * ρ ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
      (1 : ℝ) ^ (9900000 * 𝔰.n ^ 3) / 1 ^ s * (b⁻¹ ^ (5 * 𝔰.r ^ 2))) ≤
      b⁻¹ ^ 10 / deg := by
    grw [(le_div_iff₀' hd).2 hD, b2]
    simp [hF.rho_eq, field, ← pow_mul, ← pow_add, *]
    gcongr
    any_goals bound [hF.ten_le]
    clear * - hF
    obtain ⟨_, rfl⟩ := hF.mul_cube_lt_s.dest
    lia
  grw [add_div, one_div, ← ofReal_le_ofReal_iff, ofReal_add, ← hnum, ofReal_mul, ← hsmall,
    ofReal_norm, enorm_mul, enorm_floorForm_le, lintegral_mono hpoint, lintegral_add_left,
    lintegral_const_mul', headDensity, prod_range_zero, one_mul, mul_add, mul_left_comm _ 2,
    v, lintegral_smul_measure, hδ, show _ * _ ≤ .ofReal deg⁻¹ by
      simpa [← toReal_le_toReal, field, formConst, mul_eq_top, le_of_lt, *] using l]
  all_goals first | finiteness | fun_prop | positivity | simp [Size.IsHead, Size.zero_one_mem_ofSize]

set_option maxHeartbeats 16000000 in
/-- Let W, F be a cut pair of Bessel functions with the numerical conditions of `IsCutBessel`. If W
has Schur's bound with constant deg⁻¹|I|, where 0 < deg and deg·Θ ≤ b^{4r²} (Θ =
`Shape.bandConst`), then F has the band
limits `HasBandLimits` for some forms J.

Real-place Bessel integrals: band limits, energy and open-cell bound. -/
lemma hasBandLimits_of_isCutBessel [Nonempty I]
    {deg} (hd : 0 < deg) (hS : SchurLe W (.ofReal deg⁻¹ * card I))
  (hD : deg * 𝔰.bandConst ≤ b ^ (4 * 𝔰.r ^ 2)) : ∃ J, HasBandLimits b F deg J := by
  have c := hF.isCut_complexLevel
  have B := hF.isBesselFunction .cut
  have hk := hF.k_eq
  have htop : ¬ 𝔰.ϱ + 1 ≤ 𝔰.ϱ := Nat.not_succ_le_self _
  have hcontinuous : Continuous (fun z : (ℕ → ℂˣ) × (ℕ → ℂˣ) ↦
      ⟪sieveVector F z.1, sieveVector F z.2⟫_ℂ) :=
    Continuous.inner (𝕜 := ℂ) hF.continuous_sieveVector.fst' hF.continuous_sieveVector.snd'
  refine ⟨cutBandForm hF, ⟨by simp [wave], cutBandStep hF, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine fun a _ _ ↦ ?_
    simpa only [cutBandForm, if_neg htop, Matrix.gram] using
      Matrix.posSemidef_gram ℂ (fun j ↦ sieveVector F (a j))
  · simpa only [cutBandForm, if_neg htop, Function.uncurry] using hcontinuous
  · intro p q
    simpa only [cutBandForm, if_pos (Nat.zero_le 𝔰.ϱ)] using cutBandEnergy hF hd hS hD p q
  · refine fun i p q h y ↦ ?_
    have hi : i + 1 ≤ 𝔰.ϱ := Nat.succ_le_of_lt h
    rw [cutBandForm, if_pos hi]
    simpa only [IsUnit.unit_spec] using
      hF.norm_floorForm_le (j := i + 1) (p := p) (q := q) (ω := 1) hi y.unit (by simp)
        (fun Γ hp ↦ Γ.formModulus_sq_le_of_heads (i := i) c hi hp ⟨⟩ rfl (by simp))
  intro σ h p q e f
  obtain ⟨L, hL, hp, hq, _⟩ := hF.exists_gauge_isHead 𝔰.ϱ p q 0
  by_cases! t : ‖(p 𝔰.ϱ).1‖ ≤ 1
  simp [cutBandForm, sieveVector, *]
  obtain ⟨k, k', rfl⟩ := cartan_decomposition h e t
  simp [cutBandForm, sieveVector, *, inner_besselCorrelation _ c F.2 hp hq]
  nth_rw 2 [← integral_mul_left_eq_self _ (embedH k, embedH k)]; simp [mul_assoc, ← map_inv _ k',
    -map_inv, B.3, weylElem_mul_left_comm]
