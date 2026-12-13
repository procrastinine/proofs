module

public import Kpz.Profile.WaveUniformRankOne
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The logarithmic stretch at a single update

A projected mass between zero and one remains in that interval
under exponential tilting. Its first derivative is bounded there,
giving a Taylor estimate uniform over the dimension of the
subspace and the direction of the incoming line.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

def logStretch (x t : ℝ) := log (1+tilt x*t) / 2

private def tilted (x t : ℝ) := exp (2*x)*t / (1+tilt x*t)

variable {t : ℝ}

lemma stretch_pos (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) : 0 < 1+tilt x*t := by
  unfold tilt
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,mul_zero,add_zero]; norm_num
  linarith only [ht.2,mul_pos (Real.exp_pos (2*x)) h]

private lemma tilted_range (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    tilted x t ∈ Icc (0:ℝ) 1 := by
  have hp := stretch_pos ht x
  refine ⟨div_nonneg (mul_nonneg (Real.exp_pos _).le ht.1) hp.le,
    div_le_one_of_le₀ ?_ hp.le⟩
  unfold tilt
  linarith only [ht.2]

private lemma differentiated (t x : ℝ) :
    HasDerivAt (fun x => 1 + tilt x*t) (2*exp (2*x)*t) x := by
  simpa only [tilt,mul_one,mul_comm (exp _)] using!
    (((((hasDerivAt_id' x).const_mul 2).exp.sub_const 1).mul_const t).const_add 1)

private lemma tilt_rate (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    HasDerivAt (fun x => tilted x t) (2*tilted x t*(1-tilted x t)) x := by
  have hd := ((((hasDerivAt_id' x).const_mul 2).exp).mul_const t).div
    (differentiated t x) (stretch_pos ht x).ne'
  convert hd using 1
  · rfl
  unfold tilted
  have h := (stretch_pos ht x).ne'
  generalize 1+tilt x*t = q at h ⊢
  field_simp

private lemma stretch_rate (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    HasDerivAt (fun x => logStretch x t) (tilted x t) x := by
  convert ((differentiated t x).log (stretch_pos ht x).ne').div_const 2 using 1
  · rfl
  unfold tilted
  ring

private lemma from_zero {f g : ℝ → ℝ} {M : ℝ} (x : ℝ)
    (hd : ∀ y, HasDerivAt f (g y) y) (hb : ∀ y, |y| ≤ |x| → |g y| ≤ M) :
    |f x - f 0| ≤ M * |x| := by
  have hm : ∀ y ∈ Icc (-|x|) |x|, ‖deriv f y‖ ≤ M := by
    intro y hy
    rw [(hd y).deriv,Real.norm_eq_abs]
    exact hb y (abs_le.mpr hy)
  have he := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (hd y).differentiableAt) hm (abs_le.mp (show |0| ≤ |x| by simp))
      (abs_le.mp (le_refl |x|))
  simpa only [Real.norm_eq_abs,sub_zero] using he

private lemma tilt_linear (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    |tilted x t-t| ≤ |x| := by
  have he : tilted 0 t = t := by simp [tilted,tilt]
  have ha := from_zero (M:=1) x (tilt_rate ht) (fun y _ => by
    obtain ⟨h₁,h₂⟩ := tilted_range ht y
    rw [abs_le]
    constructor <;> nlinarith only [h₁,h₂,sq_nonneg (2*tilted y t-1)])
  simpa only [he,one_mul] using ha

private lemma tilt_quadratic (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    |tilted x t-t-2*t*(1-t)*x| ≤ 2*|x|^2 := by
  let f := fun y => tilted y t-2*t*(1-t)*y
  have hd (y : ℝ) : HasDerivAt f (2*tilted y t*(1-tilted y t)-2*t*(1-t)) y := by
    simpa only [mul_one] using! (tilt_rate ht y).sub ((hasDerivAt_id' y).const_mul (2*t*(1-t)))
  have hb (y : ℝ) (hy : |y| ≤ |x|) :
      |2*tilted y t*(1-tilted y t)-2*t*(1-t)| ≤ 2*|x| := by
    rw [show 2*tilted y t*(1-tilted y t)-2*t*(1-t) =
      2*(tilted y t-t)*(1-t-tilted y t) by ring,abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh : |1-t-tilted y t| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [ht.1,ht.2,(tilted_range ht y).1,(tilted_range ht y).2]
    exact (mul_le_of_le_one_right (by positivity) hh).trans
      (mul_le_mul_of_nonneg_left ((tilt_linear ht y).trans hy) (by norm_num))
  have he := from_zero x hd hb
  have h₀ : f 0 = t := by simp [f,tilted,tilt]
  rw [h₀,show f x - t = tilted x t - t - 2*t*(1-t)*x by unfold f; ring] at he
  linarith only [he]

lemma stretch_linear (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    |logStretch x t - t*x| ≤ x^2 := by
  have hd (y : ℝ) : HasDerivAt (fun y => logStretch y t-t*y) (tilted y t-t) y := by
    simpa only [mul_one] using! (stretch_rate ht y).sub ((hasDerivAt_id' y).const_mul t)
  have he := from_zero x hd (fun y hy => (tilt_linear ht y).trans hy)
  simpa only [show logStretch 0 t=0 by simp [logStretch,tilt],mul_zero,sub_zero,
    ← sq,sq_abs] using he

lemma stretch_quadratic (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    |logStretch x t - t*x - (t-t^2)*x^2| ≤ 2*|x|^3 := by
  let f := fun y => logStretch y t-t*y-(t-t^2)*y^2
  have hd (y : ℝ) : HasDerivAt f (tilted y t-t-2*t*(1-t)*y) y := by
    convert ((stretch_rate ht y).sub ((hasDerivAt_id' y).const_mul t)).sub
      (((hasDerivAt_id' y).pow 2).const_mul (t-t^2)) using 1
    ring
  have he := from_zero x hd (fun y hy =>
    (tilt_quadratic ht y).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg y) hy 2) (by norm_num)))
  rw [show f 0 = 0 by simp [f,logStretch,tilt],sub_zero] at he
  exact he.trans_eq (by ring)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
