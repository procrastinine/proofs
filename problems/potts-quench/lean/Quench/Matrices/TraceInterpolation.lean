module

public import Quench.Matrices.TraceBarrier

/-!
# Controlling a weighted sum of analytic contractions on a rectangle
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.TraceBound

open Real Potts.HarmonicBox

variable {a Y : ℝ} {z : ℂ}
  {ι : Type*} [Fintype ι] {w D : ι → ℝ} {f : ι → ℂ → ℂ} {p : ℝ}

/-- Total weight after evolution with the real endpoint slopes. -/
def total (w D : ι → ℝ) := ∑ j, w j * exp (-D j)

/-- No logarithm of a transfer eigenvalue is needed. -/
def tilt (a Y : ℝ) (w D : ι → ℝ) (f : ι → ℂ → ℂ) (p : ℝ) (z : ℂ) :=
  ∑ j, (↑(w j * exp (-D j)):ℂ) * Complex.exp (weight a Y z * (↑(D j+p):ℂ)) * f j z

theorem tilt_zero (a Y : ℝ) (w D : ι → ℝ) (p : ℝ) (h : ∀ j, f j 0 = 1) :
    tilt a Y w D f p 0 = (total w D:ℂ) := by simp [tilt,total,h]

theorem tilt_diff (a Y : ℝ) (w D : ι → ℝ) (p : ℝ)
    (h : ∀ j, DifferentiableOn ℂ (f j) (window a Y)) :
    DifferentiableOn ℂ (tilt a Y w D f p) (window a Y) := by
  unfold tilt
  refine DifferentiableOn.fun_sum (fun i _ => ?_)
  exact (((weight_diff a Y).mul_const (↑(D i + p):ℂ)).cexp.const_mul _).differentiableOn.mul
    (h i)

theorem tilt_deriv (a Y : ℝ) (w D : ι → ℝ) (p : ℝ) (h : ∀ j, f j 0 = 1)
    (hd : ∀ j, HasDerivAt (f j) (-↑(slope a Y * D j) : ℂ) 0) :
    HasDerivAt (tilt a Y w D f p) (↑(total w D * (slope a Y * p)):ℂ) 0 := by
  unfold tilt total
  rw [sum_mul,Complex.ofReal_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have he := ((((weight_deriv a Y).mul_const (↑(D j+p):ℂ)).cexp).const_mul
    (↑(w j * exp (-D j)):ℂ)).mul (hd j)
  convert he using 1
  simp only [weight_zero,zero_mul,Complex.exp_zero,h,Complex.ofReal_mul,Complex.ofReal_add]
  ring

theorem line (x p : ℝ) {r t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    exp (-x) * exp (t*(x+p)) * r ≤ (1-t) * exp (-x) + t * (exp p * r) := by
  have h := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ p)
    (sub_nonneg.mpr ht') ht (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
  rw [← exp_add,show -x+t*(x+p) = (1-t) * -x+t*p by ring]
  refine (mul_le_mul_of_nonneg_right h hr).trans ?_
  rw [add_mul,mul_assoc t]
  exact add_le_add (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr ht') (exp_pos _).le) hr') le_rfl

theorem estimate (hw : ∀ j, 0 ≤ w j) (p : ℝ) (hf : ∀ j, ‖f j z‖ ≤ 1)
    (h : 0 ≤ (weight a Y z).re) (h' : (weight a Y z).re ≤ 1) :
    ‖tilt a Y w D f p z‖ ≤ (1-(weight a Y z).re) * total w D +
      (weight a Y z).re * (exp p * ∑ j, w j * ‖f j z‖) := by
  unfold tilt total
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.norm_of_nonneg
    (mul_nonneg (hw j) (exp_pos _).le),Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  have hv := mul_le_mul_of_nonneg_left
    (line (D j) p h h' (norm_nonneg _) (hf j)) (hw j)
  linarith

end Quench.TraceBound
end
