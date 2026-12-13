module

public import Quench.Three.Contour.DilogRogers
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Rogers values forced by the plateau equation

At the positive root of x² = 1−x the two arguments on the right
of the doubling identity coincide. Together with reflection this
determines the value at the root.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open Real (goldenConj goldenRatio)

theorem rogers_root {z : ℂ} (hz : ‖z‖ < 1) (hp : 0 < z.re) (he : z^2 = 1-z) :
    rogers z = (Real.pi:ℂ)^2/10 := by
  have h₁ := rogers_double hz hp
  have h₂ := rogers_reflection (z := z) ⟨hp,(re_le_norm z).trans_lt hz⟩
  have hd : z/(1+z) = 1-z := by
    rw [div_eq_iff (slitPlane_ne_zero (right_slit (by simp;linarith)))]
    linear_combination he
  rw [he,hd] at h₁
  linear_combination (1/5)*h₁ + (3/5)*h₂

theorem small_root : (-(goldenConj:ℂ))^2 = 1-(-goldenConj) := by
  rw [neg_sq,← ofReal_pow,Real.goldenConj_sq,sub_neg_eq_add,ofReal_add,ofReal_one,add_comm]

theorem large_root : (goldenRatio:ℂ)^2 = 1+goldenRatio := by
  rw [← ofReal_pow,Real.goldenRatio_sq,ofReal_add,ofReal_one,add_comm]

theorem large_ratio : (goldenRatio:ℂ)/(1+goldenRatio) = -goldenConj := by
  have hn : (goldenRatio:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.goldenRatio_ne_zero
  rw [← large_root,sq,div_mul_eq_div_div,div_self hn,one_div,← ofReal_inv,
    Real.inv_goldenRatio,ofReal_neg]

theorem small_positive : 0 < (-(goldenConj:ℂ)).re := by
  simpa using Real.goldenConj_neg

theorem large_positive : 0 < (goldenRatio:ℂ).re := Real.goldenRatio_pos

theorem small_norm : ‖-(goldenConj:ℂ)‖ < 1 := by
  rw [norm_neg,norm_real,Real.norm_eq_abs,abs_of_neg Real.goldenConj_neg]
  linarith [Real.neg_one_lt_goldenConj]

theorem rogers_golden : rogers (-goldenConj) = (Real.pi:ℂ)^2/10 :=
  rogers_root small_norm small_positive small_root

end Quench.Potts.Contour
end
