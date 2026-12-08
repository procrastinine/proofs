import Kpz.Transport.ScalarRows

/-! Bounds for the tilted inverse-frequency integral and the rapidity amplitude. -/
noncomputable section
open Real MeasureTheory
namespace Kpz.Transport.Scalar

lemma tilt_comparison (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) :
    (2/5:ℝ)*clippedCurrent μ h ≤ tiltedCurrent μ h := by
  let f := fun w : ℝ => (h+sqrt (h^2+w^2))⁻¹
  have hf : Integrable f μ := (integrable_const h⁻¹).mono' (by unfold f; fun_prop)
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f w by dsimp [f]; positivity)]
      exact inv_anti₀ hh (le_add_of_nonneg_right (sqrt_nonneg _)))
  rw [clippedCurrent, ← integral_const_mul]
  apply integral_mono ((integrable_clippedInv μ hh).const_mul _) hf
  intro w
  let m := max h |w|
  have hm : 0 < m := hh.trans_le (le_max_left _ _)
  have h₁ : h^2 ≤ m^2 := pow_le_pow_left₀ hh.le (le_max_left _ _) _
  have h₂ : w^2 ≤ m^2 := (sq_abs w) ▸ pow_le_pow_left₀ (abs_nonneg w) (le_max_right _ _) 2
  have H : sqrt (h^2+w^2) ≤ (3/2)*m := by
    apply (sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith [sq_nonneg m]⟩
  change (2/5)*m⁻¹ ≤ (h+sqrt (h^2+w^2))⁻¹
  have hd : 0 < h+sqrt (h^2+w^2) := by positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hm hd]
  linarith [show h ≤ m from le_max_left _ _]

private lemma quartic_bound {y : ℝ} (hy : 0 ≤ y) : 2*y-y^4 ≤ 6/5 := by
  by_cases h : y ≤ 3/5
  · nlinarith [sq_nonneg (y^2)]
  · nlinarith only [mul_nonneg (sq_nonneg (y-4/5)) (by positivity : 0 ≤ y^2+(8/5)*y+48/25), h]

lemma amplitude_upper {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    rowAmplitude d s u h ≤ (6/5)/h^((1:ℝ)/3) ∧ rowAmplitude d s u h ≤ (3/5)/h := by
  let a := rowWidth s
  let W := Wu s u
  let g := gam d s
  have ha1 : 1 ≤ a := width_one hs
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hw1 : 1 ≤ W := one_le_Wu hs u
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one hw1
  have hw2 : W = |u|^2+a^2 := width_sq s u
  have hg : 0 < g := by
    have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    unfold g gam; positivity
  have hg2 : g ≤ 2*a^2 := gamma_width hd s
  have hrate := width_rate s u (a:=a) (W:=W) rfl rfl ha
  have hA : rowAmplitude d s u h = 2*|u| * g/W - g*(2*W-1)*h/2 := by
    unfold rowAmplitude
    change _ = 2*|u| * g/W - g*(2*W-1)*h/2
    change 2*|u| * g/W - g*(2-1/W)*W*h/2 = _
    field_simp <;> ring
  have hsmall : 2*|u| * g/W ≤ g/a := by
    rw [div_le_div_iff₀ hw ha]
    nlinarith only [mul_le_mul_of_nonneg_right hrate.1 hg.le]
  have hab : a^2 ≤ W := by nlinarith [sq_nonneg |u|]
  have hA' : rowAmplitude d s u h ≤ g*(1/a-a^2*h/2) := by
    rw [hA]
    have hw' : a^2 ≤ 2*W-1 := by linarith
    have hh' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' hh.le) hg.le
    rw [mul_sub]; nlinarith [show g*(1/a) = g/a by ring]
  constructor
  · let v := h^((1:ℝ)/3)
    have hv : 0 < v := rpow_pos_of_pos hh _
    have hv3 : v^3=h := by dsimp [v]; rw [← Real.rpow_mul_natCast hh.le]; norm_num
    change rowAmplitude d s u h ≤ (6/5)/v
    by_cases hp : 0 ≤ 1/a-a^2*h/2
    · have hp' := mul_le_mul_of_nonneg_right hg2 hp
      have he : 2*a^2*(1/a-a^2*h/2) = 2*a-a^4*h := by field_simp <;> ring
      rw [he] at hp'
      apply (le_div_iff₀ hv).mpr
      have hquad := quartic_bound (mul_nonneg ha.le hv.le)
      have e : (2*a-a^4*h)*v = 2*(a*v)-(a*v)^4 := by rw [← hv3]; ring
      exact (mul_le_mul_of_nonneg_right (hA'.trans hp') hv.le).trans (e ▸ hquad)
    · exact (hA'.trans (mul_nonpos_of_nonneg_of_nonpos hg.le (le_of_not_ge hp))).trans (by positivity)
  · apply (le_div_iff₀ hh).mpr
    have hu : 4*u^2*g ≤ (3/5)*W^3 := by
      refine le_of_mul_le_mul_right ?_ (show 0 < 27*a^4 by positivity)
      have hu := gamma_uniform hd hs
      change 16*g ≤ 3/5*27*a^4 at hu
      nlinarith only [mul_le_mul_of_nonneg_right hrate.2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hg.le),
        mul_le_mul_of_nonneg_right hu (pow_nonneg hw.le 3)]
    have e : rowAmplitude d s u h ≤ 2*|u| * g/W-g*W*h/2 := by
      rw [hA]; nlinarith [mul_nonneg (mul_nonneg hg.le (sub_nonneg.mpr hw1)) hh.le]
    refine (mul_le_mul_of_nonneg_right e hh.le).trans ?_
    rw [sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hw]
    have calcSq := sq_nonneg (W^2*h-2*|u|)
    have hu' := mul_nonneg hg.le calcSq
    have eabs := sq_abs u
    have hhabs : g*|u|^2 = g*u^2 := by rw [sq_abs]
    refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hw)
    nlinarith only [hu,hu',hhabs, pow_pos hw 3]

theorem tilt_of_clipped {μ : Measure ℝ} [IsFiniteMeasure μ] {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (u : ℝ) {h : ℝ} (hh : 0 < h)
    (hclip : min (3/h^((1:ℝ)/3)) ((3/2)/h) ≤ clippedCurrent μ h) :
    rowAmplitude d s u h ≤ tiltedCurrent μ h := by
  obtain ⟨h1,h2⟩ := amplitude_upper hd hs u hh
  have h3 : rowAmplitude d s u h ≤ (2/5)*min (3/h^((1:ℝ)/3)) ((3/2)/h) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2/5)]
    apply le_min
    · convert h1 using 1 <;> ring
    · convert h2 using 1 <;> ring
  exact (h3.trans (mul_le_mul_of_nonneg_left hclip (by norm_num))).trans (tilt_comparison μ hh)

end Kpz.Transport.Scalar
