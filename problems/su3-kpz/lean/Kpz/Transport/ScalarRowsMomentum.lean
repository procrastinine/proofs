import Kpz.Transport.ScalarRowsTilt

/-! Scalar one- and two-parameter rapidity tests at small nonzero momentum. -/
noncomputable section
open Real MeasureTheory
namespace Kpz.Transport.Scalar

def twoRow (μ : Measure ℝ) (d s : ℕ) (u k h : ℝ) : Prop :=
  2*|u| *gam d s/(Wu s u)^2*|cos k-(1-1/Wu s u)| -
      gam d s*(2-1/Wu s u)*h/(2*Wu s u) ≤ (rowFactor k (Wu s u))^2*tiltedCurrent μ h

private lemma width_factor (s : ℕ) (hs : 1 ≤ s) (u k : ℝ) (hD : 0 < Dk k) (hd : Dk k ≤ 1/5) :
    (2/3)*sqrt (Wu s u)*sqrt (Dk k) ≤ rowFactor k (Wu s u)*Wu s u := by
  let W := Wu s u
  let D := Dk k
  let F := rowFactor k W
  let v := sqrt W
  let r := sqrt D
  have hw := one_le_Wu hs u
  have wp : 0 < W := lt_of_lt_of_le zero_lt_one hw
  have hv : 0 < v := sqrt_pos.mpr wp
  have hr : 0 < r := sqrt_pos.mpr hD
  have hv2 : v^2=W := sq_sqrt wp.le
  have hr2 : r^2=D := sq_sqrt hD.le
  have hwf : 1 ≤ F*W := (div_le_iff₀ wp).mp (factor_ge hw k)
  change 2/3*v*r ≤ F*W
  by_cases h : v*r ≤ 1
  · nlinarith [mul_nonneg hv.le hr.le]
  have H : 1 < v*r := lt_of_not_ge h
  have hWD : 1 < W*D := by
    have eq : (v*r)^2 = W*D := by rw [mul_pow,hv2,hr2]
    nlinarith [sq_nonneg (v*r-1)]
  have hW2 : 2 ≤ W := by
    by_contra! hn
    nlinarith only [hWD, mul_le_mul_of_nonneg_left hd wp.le, hn]
  have hl : 1/2 ≤ 1-1/W := by rw [le_sub_comm, sub_self_div_two, div_le_div_iff₀ wp (by norm_num)]; linarith
  have Hsq : (F*W)^2 = 1+(1-1/W)*(W*D)^2 := by
    rw [mul_pow, show F^2 = _ from factor_sq k W]
    dsimp [D]; field_simp <;> ring
  have h2 : (W*D) ≤ (W*D)^2 := le_self_pow₀ hWD.le (by decide : 2 ≠ 0)
  have lower : (2/3*v*r)^2 ≤ (F*W)^2 := by
    rw [Hsq, mul_pow, mul_pow, hv2,hr2]
    nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (W*D)), h2,
      mul_nonneg wp.le hD.le]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity : 0 ≤ F*W) two_ne_zero).mp lower

private lemma width_current {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) (u : ℝ) :
    2*|u| *gam d s/Wu s u ≤ 4*sqrt (Wu s u) := by
  have hw := one_le_Wu hs u
  have hp : 0 < Wu s u := lt_of_lt_of_le zero_lt_one hw
  have hu : |u| ≤ sqrt (Wu s u) := by
    apply (le_sqrt (abs_nonneg _) hp.le).mpr
    rw [width_sq]; linarith [sq_nonneg (rowWidth s)]
  have hg : gam d s ≤ 2*Wu s u := by
    rw [width_sq]; nlinarith [gamma_width hd s, sq_nonneg |u|]
  apply (div_le_iff₀ hp).mpr
  nlinarith [mul_le_mul_of_nonneg_left hg (abs_nonneg u), mul_le_mul_of_nonneg_right hu hp.le]

theorem row_of_large_tail {μ : Measure ℝ} {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (u k h : ℝ) (hD : 0 < Dk k) (hD' : Dk k ≤ 1/5) (hr : 16/sqrt (Dk k) ≤ rbar μ h) :
    oneRow μ d s u k h := by
  let W := Wu s u
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one (one_le_Wu hs u)
  have hp := sqrt_pos.mpr hD
  have hn : 0 ≤ rowFactor k W := norm_nonneg _
  have hval := width_factor s hs u k hD hD'
  have H : 4*sqrt W ≤ rowFactor k W*W*(16/sqrt (Dk k)) := by
    rw [← mul_div_assoc, le_div_iff₀ hp]
    nlinarith only [hval, mul_nonneg (sqrt_nonneg W) hp.le]
  have H' := H.trans (mul_le_mul_of_nonneg_left hr (mul_nonneg hn hw.le))
  unfold oneRow
  have h1 := width_current hd hs u
  change 2*|u| *gam d s/W ≤ 4*sqrt W at h1
  change 2*|u| *gam d s/W^2 ≤ _
  rw [pow_two, ← div_div, div_le_iff₀ hw]
  nlinarith only [h1,H',mul_nonneg (mul_nonneg (sqrt_nonneg ((1+(1-1/W))*gam d s/W)) (sqrt_nonneg (psi μ h))) hw.le]

private lemma signed_row_upper {d s : ℕ} (hs : 1 ≤ s) (u k h : ℝ)
    (hc : 0 ≤ cos k-(1-1/Wu s u)) :
    2*|u| *gam d s/(Wu s u)^2*|cos k-(1-1/Wu s u)| - gam d s*(2-1/Wu s u)*h/(2*Wu s u)
       ≤ rowAmplitude d s u h/(Wu s u)^2 := by
  let W := Wu s u
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one (one_le_Wu hs u)
  have H : cos k-(1-1/W) ≤ 1/W := by linarith [cos_le_one k]
  rw [abs_of_nonneg hc]
  have hg := gam_nonneg d s
  have hmul := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 2*|u| *gam d s/W^2)
  change 2*|u| *gam d s/W^2*_ - _ ≤ _
  refine sub_le_sub_right hmul _ |>.trans_eq ?_
  unfold rowAmplitude
  change 2*|u| *gam d s/W^2*(1/W) - gam d s*(2-1/W)*h/(2*W) = (2*|u| *gam d s/W - gam d s*(2-1/W)*W*h/2)/W^2
  field_simp <;> ring

private theorem two_of_cases {μ : Measure ℝ} {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (u k : ℝ) {h : ℝ} (hh : 0 < h) (hD : 0 ≤ Dk k) (hD' : Dk k ≤ 1/5)
    (hpos : 0 ≤ cos k-(1-1/Wu s u) → twoRow μ d s u k h)
    (htd : 2*Dk k ≤ tiltedCurrent μ h ∨ 2*(Dk k)^3 ≤ h) : twoRow μ d s u k h := by
  let W := Wu s u
  let D := Dk k
  let g := gam d s
  let F := rowFactor k W
  let T := tiltedCurrent μ h
  have hw1 : 1 ≤ W := one_le_Wu hs u
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one hw1
  have hg : 0 ≤ g := gam_nonneg d s
  have hT : 0 ≤ T := integral_nonneg fun w => inv_nonneg.mpr (by positivity)
  have hf : F^2 = (1/W)^2 + (1-1/W)*D^2 := factor_sq k W
  have hl : 0 ≤ 1-1/W := sub_nonneg.mpr ((div_le_one hw).2 hw1)
  have hcos : cos k-(1-1/W) = 1/W - D^2/2 := by have e := Dk_sq k; dsimp [D]; linarith
  change 2*|u| *g/W^2*|cos k-(1-1/W)| - g*(2-1/W)*h/(2*W) ≤ F^2*T
  by_cases hc : 0 ≤ cos k-(1-1/W)
  · exact hpos hc
  rw [abs_of_neg (lt_of_not_ge hc), hcos]
  have hD2 : 1/W < D^2/2 := by rw [hcos] at hc; linarith
  have hsmall : 1/W ≤ 1/50 := by
    have h := pow_le_pow_left₀ hD hD' 2
    change D^2 ≤ (1/5:ℝ)^2 at h
    linarith
  have uw : |u|/W ≤ (3/4)*D := by
    have hw2 : |u|^2 ≤ W := by dsimp [W]; rw [width_sq]; linarith [sq_nonneg (rowWidth s)]
    have he := (div_lt_iff₀ hw).mp hD2
    apply (div_le_iff₀ hw).mpr
    apply (pow_le_pow_iff_left₀ (abs_nonneg u) (by positivity : 0 ≤ 3/4*D*W) two_ne_zero).mp
    nlinarith only [hw2, mul_lt_mul_of_pos_right he hw, hw]
  have factor : 2*|u| *g/W^2*(-(1/W-D^2/2)) ≤ g/W*(|u|/W*D^2) := by
    have eq : g/W*(|u|/W*D^2) = (2*|u| *g/W^2)*(D^2/2) := by ring
    rw [eq]
    gcongr
    linarith [one_div_pos.mpr hw]
  have C := mul_le_mul_of_nonneg_right uw (sq_nonneg D)
  have C' := mul_le_mul_of_nonneg_left C (div_nonneg hg hw.le)
  have negTerm : g/W*(h/2) ≤ g*(2-1/W)*h/(2*W) := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ 2-1/W by linarith) (mul_nonneg (div_nonneg hg hw.le) hh.le)
    linarith only [show g/W*(h/2) = (g/W*h)/2 by ring, show g*(2-1/W)*h/(2*W) = (2-1/W)*(g/W*h)/2 by ring, this]
  have hhD : 0 ≤ D^3 := pow_nonneg hD _
  rcases htd with h | hdiff
  · have gw : g/W ≤ 2 := by
      rw [div_le_iff₀ hw]
      have t := gamma_width hd s
      change g ≤ _ at t
      rw [show W = |u|^2+(rowWidth s)^2 from width_sq s u]; nlinarith [sq_nonneg |u|]
    have gbound := mul_le_mul_of_nonneg_right gw (show 0 ≤ 3/4*D*D^2 by positivity)
    have hf' : 3/4*D^2 ≤ F^2 := by nlinarith [mul_le_mul_of_nonneg_right (show 3/4 ≤ 1-1/W by linarith) (sq_nonneg D), sq_nonneg (1/W)]
    have rhs := mul_le_mul hf' h (mul_nonneg (by norm_num) hD) (sq_nonneg F)
    nlinarith only [factor,C',gbound,rhs,negTerm,mul_nonneg (div_nonneg hg hw.le) (half_pos hh).le]
  · have A : 3/4*D*D^2 ≤ h/2 := by nlinarith
    have B := mul_le_mul_of_nonneg_left A (div_nonneg hg hw.le)
    linarith [mul_nonneg (sq_nonneg F) hT]

theorem two_of_tilt {μ : Measure ℝ} {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (u k : ℝ) {h : ℝ} (hh : 0 < h) (hD : 0 ≤ Dk k) (hD' : Dk k ≤ 1/5)
    (hta : rowAmplitude d s u h ≤ tiltedCurrent μ h)
    (htd : 2*Dk k ≤ tiltedCurrent μ h ∨ 2*(Dk k)^3 ≤ h) : twoRow μ d s u k h := by
  apply two_of_cases hd hs u k hh hD hD' _ htd
  intro hc
  refine (signed_row_upper hs u k h hc).trans ?_
  let W := Wu s u
  have hw1 : 1 ≤ W := one_le_Wu hs u
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one hw1
  have hT : 0 ≤ tiltedCurrent μ h := integral_nonneg fun w => inv_nonneg.mpr (by positivity)
  have hl : 0 ≤ 1-1/W := sub_nonneg.mpr ((div_le_one hw).2 hw1)
  have hf : (1/W)^2 ≤ (rowFactor k W)^2 := by rw [factor_sq]; linarith [mul_nonneg hl (sq_nonneg (Dk k))]
  have H := (div_le_div_of_nonneg_right hta (sq_nonneg W)).trans_eq (show tiltedCurrent μ h/W^2 = (1/W)^2*tiltedCurrent μ h by ring)
  exact H.trans (mul_le_mul_of_nonneg_right hf hT)

theorem two_of_large_clipped {μ : Measure ℝ} [IsFiniteMeasure μ] {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (u k : ℝ) {h : ℝ} (hh : 0 < h) (hD : 0 < Dk k) (hD' : Dk k ≤ 1/5)
    (hclip : 16/sqrt (Dk k) ≤ clippedCurrent μ h) : twoRow μ d s u k h := by
  let r := sqrt (Dk k)
  let W := Wu s u
  let T := tiltedCurrent μ h
  let F := rowFactor k W
  have hr : 0 < r := sqrt_pos.mpr hD
  have hw1 : 1 ≤ W := one_le_Wu hs u
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one hw1
  have hT := tilt_comparison μ hh
  change _ ≤ T at hT
  have ht : 6 ≤ T*r := by
    have a := (div_le_iff₀ hr).mp hclip
    nlinarith only [a, mul_le_mul_of_nonneg_right hT hr.le]
  have h2 : 2*Dk k ≤ T := by
    have hr1 : r ≤ 1 := by nlinarith [sq_sqrt hD.le, hD']
    refine le_of_mul_le_mul_right ?_ hr
    nlinarith [mul_le_mul_of_nonneg_left hr1 hD.le]
  apply two_of_cases hd hs u k hh hD.le hD' _ (Or.inl h2)
  intro hc
  have A := signed_row_upper (d := d) hs u k h hc
  refine A.trans ?_
  have hpos : 0 ≤ 2-1/W := by have := (div_le_one hw).mpr hw1; linarith
  have hg := gam_nonneg d s
  have hsml : rowAmplitude d s u h ≤ 4*sqrt W := by
    refine le_trans ?_ (width_current hd hs u)
    change 2*|u| *gam d s/W-gam d s*(2-1/W)*W*h/2 ≤ _
    linarith [div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hg hpos) hw.le) hh.le) (by norm_num : (0:ℝ) ≤ 2)]
  have hWF : 1 ≤ F*W := (div_le_iff₀ hw).mp (factor_ge hw1 k)
  have hf2 : F*W ≤ (F*W)^2 := le_self_pow₀ hWF (by decide : 2 ≠ 0)
  have H := (width_factor s hs u k hD hD').trans hf2
  change 2/3*sqrt W*r ≤ (F*W)^2 at H
  have hT0 : 0 ≤ T := by linarith
  change rowAmplitude d s u h / W^2 ≤ F^2*T
  apply (div_le_iff₀ (sq_pos_of_pos hw)).mpr
  refine hsml.trans (le_of_mul_le_mul_right ?_ hr)
  nlinarith only [mul_le_mul_of_nonneg_right H hT0, mul_le_mul_of_nonneg_left ht (sqrt_nonneg W),
    mul_nonneg (sqrt_nonneg W) hr.le, mul_le_mul_of_nonneg_left ht (sq_nonneg (F*W)),
    mul_le_mul_of_nonneg_right H (by norm_num : (0:ℝ) ≤ 6)]

/-- Conversion from the positive frequency cutoff to the original real dual parameter. -/
theorem two_parameter_of_scaled {μ : Measure ℝ} {d s : ℕ} (hs : 1 ≤ s) (u k b : ℝ)
    (H : ∀ h > 0, twoRow μ d s u k h) :
    |b| * (2*|u| *gam d s/(Wu s u)^2)*|cos k-(1-1/Wu s u)| - gam d s*(1+(1-1/Wu s u))/(2*Wu s u)
      ≤ (rowFactor k (Wu s u))^2 * ∫ w : ℝ, b^2/(1+sqrt (1+b^2*w^2)) ∂μ := by
  have hp : 0 < Wu s u := lt_of_lt_of_le zero_lt_one (one_le_Wu hs u)
  have hl : 0 ≤ 1-1/Wu s u := sub_nonneg.mpr ((div_le_one hp).2 (one_le_Wu hs u))
  have hg := gam_nonneg d s
  by_cases e : b = 0
  · subst b
    simp only [abs_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div, integral_zero,
      mul_zero, zero_sub, neg_nonpos]
    exact div_nonneg (mul_nonneg hg (by linarith)) (by positivity)
  let v := |b|
  have hv : 0 < v := abs_pos.mpr e
  have hv2 : v^2 = b^2 := sq_abs b
  have hx (w : ℝ) : b^2/(1+sqrt (1+b^2*w^2)) = v*(v⁻¹+sqrt ((v⁻¹)^2+w^2))⁻¹ := by
    have root : sqrt (1+b^2*w^2) = v*sqrt ((v⁻¹)^2+w^2) := by
      apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
      rw [sq_sqrt (by positivity), mul_pow, sq_sqrt (by positivity), ← hv2]
      field_simp <;> ring
    rw [root, ← hv2]
    have hden : 0 < v⁻¹+sqrt ((v⁻¹)^2+w^2) := by positivity
    have hp' : 0 < 1+v*sqrt ((v⁻¹)^2+w^2) := by positivity
    rw [← div_eq_mul_inv, div_eq_div_iff hp'.ne' hden.ne']
    field_simp <;> ring
  simp_rw [hx]
  rw [integral_const_mul]
  have T := mul_le_mul_of_nonneg_left (H v⁻¹ (inv_pos.mpr hv)) hv.le
  unfold twoRow at T
  change _ ≤ _*(v*tiltedCurrent μ v⁻¹)
  have e2 : v*(gam d s*(2-1/Wu s u)*v⁻¹/(2*Wu s u)) =
             gam d s*(1+(1-1/Wu s u))/(2*Wu s u) := by field_simp; ring
  change v*_*_ - _ ≤ _
  linarith only [T,e2]

end Kpz.Transport.Scalar
