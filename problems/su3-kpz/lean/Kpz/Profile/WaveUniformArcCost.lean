module

public import Kpz.Profile.WaveUniformEnergy
public import Kpz.Profile.WaveUniformHarmonic

/-!
# The scalar clock on the semicircle

For a fixed rapidity we compute the real part of the first order
logarithmic increment. Bounds for its variation in the rapidity
are uniform over the whole semicircle, including the ends.
-/

@[expose] public section

noncomputable section

open Real Matrix

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {R v u : ℝ}

def response (R v : ℝ) (w : ℂ) : ℂ :=
  Complex.I * R * w / (1 + ((v*R:ℝ):ℂ)*w)

lemma denominator_lower (hv : |v*R| ≤ 1/2) {w : ℂ} (hw : ‖w‖ = 1) :
    1/2 ≤ ‖1 + ((v*R:ℝ):ℂ)*w‖ := by
  have h := norm_sub_le (1 + ((v*R:ℝ):ℂ)*w) (((v*R:ℝ):ℂ)*w)
  rw [add_sub_cancel_right,norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs,norm_one] at h
  linarith only [h,hv]

lemma response_bound (hr : 0 < R) (hv : |v*R| ≤ 1/2) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖response R v w‖ ≤ 2*R := by
  have h := denominator_lower hv hw
  rw [response,norm_div,norm_mul,norm_mul,hw,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg hr.le,one_mul,mul_one,div_le_iff₀ (by linarith only [h])]
  linarith only [mul_le_mul_of_nonneg_left h hr.le]

lemma response_diff (hr : 0 < R) (hu : |u*R| ≤ 1/2) (hv : |v*R| ≤ 1/2)
    {w : ℂ} (hw : ‖w‖ = 1) : ‖response R u w - response R v w‖ ≤ 4*R^2*|u-v| := by
  let d (t : ℝ) := 1 + ((t*R:ℝ):ℂ)*w
  have hn : ∀ t, |t*R| ≤ 1/2 → d t ≠ 0 :=
    fun t h => norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (denominator_lower h hw))
  have he : response R u w - response R v w =
      response R v w * (((v-u:ℝ):ℂ)*(R:ℂ)*w) / d u := by
    change _ / d u - _ / d v = (_ / d v) * _ / d u
    field_simp [hn u hu,hn v hv]
    simp only [d,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  have hl : 1/2 ≤ ‖d u‖ := denominator_lower hu hw
  rw [he,norm_div,norm_mul,norm_mul,norm_mul,hw,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg hr.le,Real.norm_eq_abs,abs_sub_comm,
    div_le_iff₀ (by linarith only [hl])]
  refine (mul_le_mul_of_nonneg_right (response_bound hr hv hw) (by positivity : 0 ≤ |u-v| * R)).trans ?_
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*R^2*|u-v|))

def clockDensity (R θ v : ℝ) := (response R v (-Arc.arc θ)).re^2

lemma response_real (R θ v : ℝ) :
    (response R v (-Arc.arc θ)).re = -(R*sin θ)/(1-2*cos θ*(v*R)+(v*R)^2) := by
  have hh : Complex.normSq (1 + ((v*R:ℝ):ℂ)*(-Arc.arc θ)) =
      1-2*cos θ*(v*R)+(v*R)^2 := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,
      Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.neg_re,Complex.neg_im,(Arc.arc_parts θ).1,(Arc.arc_parts θ).2]
    linear_combination (v*R)^2 * Real.sin_sq_add_cos_sq θ
  rw [response,Complex.div_re,hh]
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,
    Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.neg_re,Complex.neg_im,(Arc.arc_parts θ).1,(Arc.arc_parts θ).2,Complex.I_re,Complex.I_im]
  ring

lemma clockDensity_formula (R θ v : ℝ) :
    clockDensity R θ v = (R*sin θ)^2 / (1-2*cos θ*(v*R)+(v*R)^2)^2 := by
  rw [clockDensity,response_real,div_pow,neg_sq]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
