import Mathlib

namespace RHNative

noncomputable section

/-- The continuous prime sum whose integer values differ from the centered cyclotomic
sum by the elementary factorial remainder when `c = 1 + γ`. -/
def finitePrimePrimitive (K : ℕ) (c x : ℝ) : ℝ :=
  x * Real.log x - c * x - ∑ n ∈ Finset.range (K + 1),
    ArithmeticFunction.vonMangoldt n * max 0 (x / (n : ℝ) - 1)

def primePrimitive (c x : ℝ) : ℝ := finitePrimePrimitive ⌊x⌋₊ c x

theorem primePrimitive_eq_of_floor_le (c : ℝ) {x : ℝ} {K : ℕ} (h : ⌊x⌋₊ ≤ K) :
    primePrimitive c x = finitePrimePrimitive K c x := by
  unfold primePrimitive finitePrimePrimitive
  apply congrArg (fun S : ℝ => x * Real.log x - c * x - S)
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right h 1))
  intro n _ hn
  have hn' : ⌊x⌋₊ + 1 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
  have hxn : x ≤ (n : ℝ) := by
    have hc : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn'
    exact (Nat.lt_floor_add_one x).le.trans hc
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hfrac : x / (n : ℝ) ≤ 1 := (div_le_iff₀ hnpos).mpr (by simpa using hxn)
  simp [max_eq_left (sub_nonpos.mpr hfrac)]

private theorem log_tangent_upper {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * Real.log y ≤ x * Real.log x + (1 + Real.log x) * (y - x) + (y - x)^2 / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  calc
    y * Real.log y = y * Real.log x + y * (Real.log y - Real.log x) := by ring
    _ ≤ y * Real.log x + y * (y / x - 1) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h hy.le)
    _ = _ := by field_simp [hx.ne'] <;> ring

private theorem adjacentFourthPowerGap {r : ℝ} (hr : 1 ≤ r) :
    (r + 1)^4 - r^4 ≤ 15 * r^3 := by
  have hfactor : 0 ≤ 11*r^2 + 5*r + 1 := by nlinarith [sq_nonneg r]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) hfactor]

private theorem quadraticLoss {r x y : ℝ} (hr : 1 ≤ r)
    (hax : r^4 ≤ x) (hxb : x ≤ (r+1)^4) (hay : r^4 ≤ y) (hyb : y ≤ (r+1)^4) :
    (y-x)^2 / x ≤ 225*r^2 := by
  have hrpos : 0 < r := by linarith
  have hx : 0 < x := lt_of_lt_of_le (pow_pos hrpos 4) hax
  have hgap := adjacentFourthPowerGap hr
  have hp : 0 ≤ 15*r^3 + (y-x) := by linarith
  have hn : 0 ≤ 15*r^3 - (y-x) := by linarith
  apply (div_le_iff₀ hx).mpr
  nlinarith only [mul_nonneg hp hn, mul_le_mul_of_nonneg_left hax
    (show 0 ≤ 225*r^2 by positivity)]

private theorem ramp_chord {a b u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u + v = 1) (hx : x = u*a + v*b) (n : ℕ) :
    max 0 (x/(n : ℝ)-1) ≤ u * max 0 (a/n-1) + v * max 0 (b/n-1) := by
  apply max_le
  · exact add_nonneg (mul_nonneg hu (le_max_left ..)) (mul_nonneg hv (le_max_left ..))
  · calc
      x/(n : ℝ)-1 = (u*a + v*b)/n - (u+v) := by rw [← hx, hs]
      _ = u*(a/n-1) + v*(b/n-1) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) hu)
        (mul_le_mul_of_nonneg_left (le_max_right ..) hv)

private theorem primeSum_chord (K : ℕ) {a b u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u + v = 1) (hx : x = u*a + v*b) :
    (∑ n ∈ Finset.range (K+1), ArithmeticFunction.vonMangoldt n * max 0 (x/(n:ℝ)-1))
      ≤ u*(∑ n ∈ Finset.range (K+1), ArithmeticFunction.vonMangoldt n * max 0 (a/(n:ℝ)-1))
      + v*(∑ n ∈ Finset.range (K+1), ArithmeticFunction.vonMangoldt n * max 0 (b/(n:ℝ)-1)) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  have h := mul_le_mul_of_nonneg_left (ramp_chord hu hv hs hx n)
    (ArithmeticFunction.vonMangoldt_nonneg (n := n))
  convert h using 1 <;> ring

/-- Interpolation of the actual finite von Mangoldt primitive between two fourth
powers costs at most `225*m²`, uniformly in the truncation and the linear centering. -/
theorem finitePrimePrimitive_fourthPower_lower (K : ℕ) (c : ℝ) {m : ℕ}
    (hm : 1 ≤ m) {x L : ℝ} (hax : (m:ℝ)^4 ≤ x) (hxb : x ≤ ((m:ℝ)+1)^4)
    (ha : L ≤ finitePrimePrimitive K c ((m:ℝ)^4))
    (hb : L ≤ finitePrimePrimitive K c (((m:ℝ)+1)^4)) :
    L - 225*(m:ℝ)^2 ≤ finitePrimePrimitive K c x := by
  let a := (m:ℝ)^4
  let b := ((m:ℝ)+1)^4
  have hr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : 0 < (m:ℝ) := by linarith
  have hapos : 0 < a := pow_pos hmpos 4
  have hab : a < b := by
    dsimp [a,b]
    nlinarith only [hmpos, pow_nonneg hmpos.le 2, pow_nonneg hmpos.le 3]
  have hxpos := hapos.trans_le hax
  let u := (b-x)/(b-a)
  let v := (x-a)/(b-a)
  have hd : 0 < b-a := sub_pos.mpr hab
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hxb) hd.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hax) hd.le
  have hs : u+v = 1 := by dsimp [u,v]; field_simp [hd.ne'] <;> ring
  have hx : x = u*a + v*b := by dsimp [u,v]; field_simp [hd.ne'] <;> ring
  let loss := 225*(m:ℝ)^2
  have hlog (y : ℝ) (hay : a ≤ y) (hyb : y ≤ b) :
      y * Real.log y ≤ x * Real.log x + (1 + Real.log x) * (y-x) + loss := by
    exact (log_tangent_upper hxpos (hapos.trans_le hay)).trans
      (add_le_add le_rfl (quadraticLoss hr hax hxb hay hyb))
  have hconv : u*(a * Real.log a) + v*(b * Real.log b) ≤ x * Real.log x + loss := by
    calc
      _ ≤ u*(x * Real.log x + (1+Real.log x)*(a-x) + loss)
          + v*(x * Real.log x + (1+Real.log x)*(b-x) + loss) :=
        add_le_add (mul_le_mul_of_nonneg_left (hlog a le_rfl hab.le) hu)
          (mul_le_mul_of_nonneg_left (hlog b hab.le le_rfl) hv)
      _ = (u+v)*(x * Real.log x + loss) + (1+Real.log x)*(u*a+v*b-(u+v)*x) := by ring
      _ = _ := by rw [hs, ← hx]; ring
  have hlinear : u*(c*a) + v*(c*b) = c*x := by rw [hx]; ring
  have hlow : L ≤ u * finitePrimePrimitive K c a + v * finitePrimePrimitive K c b := by
    calc
      L = (u+v)*L := by rw [hs, one_mul]
      _ = u*L + v*L := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
  have hsum := primeSum_chord K hu hv hs hx
  unfold finitePrimePrimitive at hlow ⊢
  change L - loss ≤ _
  nlinarith only [hlow, hlinear, hsum, hconv]

theorem primePrimitive_fourthPower_lower (c : ℝ) {m : ℕ}
    (hm : 1 ≤ m) {x L : ℝ} (hax : (m:ℝ)^4 ≤ x) (hxb : x ≤ ((m:ℝ)+1)^4)
    (ha : L ≤ primePrimitive c ((m:ℝ)^4))
    (hb : L ≤ primePrimitive c (((m:ℝ)+1)^4)) :
    L - 225*(m:ℝ)^2 ≤ primePrimitive c x := by
  let K : ℕ := (m+1)^4
  have hB : ((m:ℝ)+1)^4 = (K:ℝ) := by simp [K]
  have haK := Nat.floor_le_of_le ((hax.trans hxb).trans_eq hB)
  have hbK := Nat.floor_le_of_le hB.le
  have hxK := Nat.floor_le_of_le (hxb.trans_eq hB)
  rw [primePrimitive_eq_of_floor_le c haK] at ha
  rw [primePrimitive_eq_of_floor_le c hbK] at hb
  rw [primePrimitive_eq_of_floor_le c hxK]
  exact finitePrimePrimitive_fourthPower_lower K c hm hax hxb ha hb

/-- A lower bound of square-root order on every fourth power gives the same
order at every real argument above 16. -/
theorem primePrimitive_sqrt_lower_of_fourthPower (c D : ℝ) (hD : 0 ≤ D)
    (hp : ∀ m : ℕ, 2 ≤ m → -(D*(m:ℝ)^2) ≤ primePrimitive c ((m:ℝ)^4))
    {x : ℝ} (hx : 16 ≤ x) :
    -((4*D+225)*Real.sqrt x) ≤ primePrimitive c x := by
  let r := Real.sqrt (Real.sqrt x)
  let m := ⌊r⌋₊
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r^4 = x := calc
    r^4 = (r^2)^2 := by ring
    _ = x := by rw [hr2, Real.sq_sqrt (by linarith : 0 ≤ x)]
  have hrmin : 2 ≤ r := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    convert hx using 1 <;> norm_num
  have hm : 2 ≤ m := Nat.le_floor (by simpa using hrmin)
  have hmr : (m:ℝ) ≤ r := Nat.floor_le hr
  have hrm : r ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one r).le
  have hmn : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
  have hax := (pow_le_pow_left₀ hmn hmr 4).trans_eq hr4
  have hxb := hr4.symm.le.trans (pow_le_pow_left₀ hr hrm 4)
  have hmsq := (pow_le_pow_left₀ hmn hmr 2).trans_eq hr2
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hsucc : ((m:ℝ)+1)^2 ≤ 4*(m:ℝ)^2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (m:ℝ)+1 by linarith) (show (m:ℝ)+1 ≤ 2*m by linarith) 2
    nlinarith only [h]
  have hleft : -(D*((m:ℝ)+1)^2) ≤ primePrimitive c ((m:ℝ)^4) := by
    refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hD)) (hp m hm)
    exact pow_le_pow_left₀ hmn (by linarith) 2
  have hright : -(D*((m:ℝ)+1)^2) ≤ primePrimitive c (((m:ℝ)+1)^4) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hp (m+1) (by omega)
  have hind := primePrimitive_fourthPower_lower c (by omega : 1 ≤ m) hax hxb hleft hright
  nlinarith only [hind, mul_le_mul_of_nonneg_left hsucc hD,
    mul_le_mul_of_nonneg_left hmsq (show 0 ≤ 4*D+225 by linarith)]

end

end RHNative
