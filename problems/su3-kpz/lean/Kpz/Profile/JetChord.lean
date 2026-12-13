module

public import Kpz.Profile.WaveAngleStep
public import Mathlib.Tactic.LinearCombination

/-!
# A common reference angle for both fusion channels

Fixing the reference angle before averaging leaves a constant
coefficient in front of the difference between the paired and fused
multipliers. Thus an estimate after smearing in rapidity suffices.
-/

@[expose] public section
noncomputable section

open Real
open scoped ComplexConjugate

namespace Kpz.Profile.Cut.Jet
open Kpz.Profile.Cut.Angle

lemma re_unit (x : ℝ) : (Angle.unit x).re = cos x :=
  Complex.exp_ofReal_mul_I_re x

lemma chord_sq (x y : ℝ) : ‖Angle.unit y - Angle.unit x‖^2 ≤ 2*(y-x)^2 := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    re_unit,re_unit,unit_im,unit_im]
  have hs := sq_le_sq.mpr (abs_sin_sub_sin_le y x)
  have hc := sq_le_sq.mpr (abs_cos_sub_cos_le y x)
  linarith only [hs,hc]

lemma chord_one_sq (x : ℝ) : ‖Angle.unit x - 1‖^2 = 2*(1-cos x) := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,norm_unit,map_one,mul_one,re_unit]
  ring

lemma defect_step (x y : ℝ) : |Angle.defect y - Angle.defect x| ≤
    4*(y-x)^2 + (1-cos x) := by
  by_cases h : |y-x| ≤ 1
  · refine (defect_sub h).trans ?_
    nlinarith only [sq_nonneg (‖Angle.unit x-1‖ - ‖Angle.unit y-Angle.unit x‖),
      chord_sq x y,chord_one_sq x,sq_nonneg (y-x)]
  · rw [show Angle.defect y - Angle.defect x = y-x - (sin y - sin x) by
      unfold Angle.defect; ring]
    refine (abs_sub _ _).trans ((add_le_add le_rfl (abs_sin_sub_sin_le y x)).trans ?_)
    nlinarith [sq_abs (y-x),cos_le_one x]

lemma norm_step_sq (a b c : ℂ) :
    ‖a-c‖^2 ≤ 2*‖a-b‖^2 + 2*‖b-c‖^2 := by
  have h : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (a-b) (b-c)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖a-b‖-‖b-c‖)]

lemma unit_remainder {f b : ℂ} (hf : ‖f‖ = 1) (hb : ‖b‖ = 1) :
    b.im - f.im - f.re * ((b-f) * conj f).im = -(f.im/2) * ‖b-f‖^2 := by
  have h := Complex.normSq_eq_norm_sq f
  rw [hf,one_pow,Complex.normSq_apply] at h
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,hf,hb]
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im]
  linear_combination -b.im * h

lemma product_remainder {f b c : ℂ} (hf : ‖f‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    |2*f.im + f.re * (b*c * (conj f)^2).im - (b.im+c.im)| ≤
      ‖b-f‖^2 + ‖c-f‖^2 := by
  let r := (b-f)*(c-f)*(conj f)^2
  have h₁ : f * conj f = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hf,one_pow,Complex.ofReal_one]
  have h₂ : b*c * (conj f)^2 = 1 + (b-f)*conj f + (c-f)*conj f + r := by
    unfold r
    linear_combination ((b+c-f)*conj f + 1) * h₁
  have h₃ : |r.im| ≤ ‖b-f‖ * ‖c-f‖ := by
    refine (Complex.abs_im_le_norm _).trans_eq ?_
    simp [r,norm_pow,hf]
  have h₄ : 2*f.im + f.re * (b*c * (conj f)^2).im - (b.im+c.im) =
      (f.im/2) * (‖b-f‖^2 + ‖c-f‖^2) + f.re * r.im := by
    rw [h₂]
    simp only [Complex.add_im,Complex.one_im]
    linarith only [unit_remainder hf hb,unit_remainder hf hc]
  rw [h₄]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖b-f‖^2 + ‖c-f‖^2),
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (1:ℝ)/2 * (‖b-f‖^2 + ‖c-f‖^2) + 1 * (‖b-f‖*‖c-f‖) := by
      have := (Complex.abs_re_le_norm f).trans_eq hf
      have := (Complex.abs_im_le_norm f).trans_eq hf
      gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖b-f‖-‖c-f‖)]

def offset (x : ℝ) := sin x - x*cos x

def direction (x : ℝ) : ℂ := (cos x:ℂ) * (conj (Angle.unit x))^2

lemma direction_bound (x : ℝ) : ‖direction x‖ ≤ 1 := by
  rw [direction,norm_mul,norm_pow,Complex.norm_conj,norm_unit,one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  exact abs_cos_le_one x

lemma direction_apply (x : ℝ) (z : ℂ) :
    (direction x * z).im = cos x * (z * (conj (Angle.unit x))^2).im := by
  rw [direction,mul_assoc,mul_comm (_^2) z,Complex.im_ofReal_mul]

lemma direction_chord (x y H : ℝ) :
    (direction x * (Angle.unit H * Angle.unit y^2)).im = cos x * sin (H+2*(y-x)) := by
  have hx : Angle.unit (-x) = conj (Angle.unit x) := by
    apply Complex.ext <;> simp [re_unit]
  rw [direction_apply,←hx, mul_assoc,← mul_pow,←unit_add,← unit_im (H+2*(y-x)),
    unit_add H, two_mul,unit_add (y-x),sub_eq_add_neg,pow_two]

lemma pair_remainder (x y H : ℝ) :
    |cos x * (H+2*y) + 2*offset x -
      (direction x * (Angle.unit H * Angle.unit y^2)).im - 2*sin x| ≤
      |Angle.defect H| + (1-cos H) + 16*(y-x)^2 := by
  rw [direction_chord,show cos x*(H+2*y) + 2*offset x -
      cos x * sin (H+2*(y-x)) - 2*sin x = cos x * Angle.defect (H+2*(y-x)) by
    unfold offset Angle.defect; ring, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one x)).trans ?_
  linarith only [defect_step H (H+2*(y-x)),
    abs_sub_abs_le_abs_sub (Angle.defect (H+2*(y-x))) (Angle.defect H)]

lemma channel_remainder (x y : ℝ) {b c : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    |2*sin x + (direction x * (b*c)).im - (b.im + c.im)| ≤
      8*(y-x)^2 + 2*(‖b-Angle.unit y‖^2 + ‖c-Angle.unit y‖^2) := by
  have h := product_remainder (norm_unit x) hb hc
  rw [re_unit,unit_im,← direction_apply] at h
  refine h.trans ?_
  linarith only [norm_step_sq b (Angle.unit y) (Angle.unit x),
    norm_step_sq c (Angle.unit y) (Angle.unit x), chord_sq x y]

def interpolate (r : ℝ) (b c : ℝ) := (1-r)*b+r*c

lemma interpolate_bound {r x y X Y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hb : |x| ≤ X) (hc : |y| ≤ Y) : |interpolate r x y| ≤ interpolate r X Y := by
  unfold interpolate
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr'),abs_of_nonneg hr]
  gcongr

lemma fusion_remainder (x y H : ℝ) {b c d e : ℂ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (he : ‖e‖ = 1) :
    |cos x * (H+2*y) + 2*offset x -
      interpolate r (b.im+c.im) (d.im+e.im) -
      (direction x * (Angle.unit H * Angle.unit y^2 -
        ((1-(r:ℂ))*(b*c) + r*(d*e)))).im| ≤
    |Angle.defect H| + (1-cos H) + 24*(y-x)^2 + 2*interpolate r
      (‖b-Angle.unit y‖^2 + ‖c-Angle.unit y‖^2) (‖d-Angle.unit y‖^2 + ‖e-Angle.unit y‖^2) := by
  have h := interpolate_bound hr hr' (channel_remainder x y hb hc) (channel_remainder x y hd he)
  have hu := abs_add_le
    (cos x * (H+2*y) + 2*offset x -
      (direction x * (Angle.unit H * Angle.unit y^2)).im - 2*sin x)
    (interpolate r (2*sin x + (direction x * (b*c)).im - (b.im + c.im))
      (2*sin x + (direction x * (d*e)).im - (d.im + e.im)))
  have hl := hu.trans (add_le_add (pair_remainder x y H) h)
  rw [mul_sub,mul_add (direction x),←Complex.ofReal_one,←Complex.ofReal_sub,
    mul_left_comm (direction x) _ (b*c),mul_left_comm (direction x) _ (d*e),
    Complex.sub_im,Complex.add_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul]
  unfold interpolate at hl ⊢
  convert hl using 1
  · congr 1; ring
  · ring

end Kpz.Profile.Cut.Jet
