module

public import Squeezing.WeakAxisPrepare

@[expose] public section

/-!
# A quadratic moment estimate before taking any expectation in time
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {g c h t a : ℝ} {v w : Space N}

open Clipped.Path (cycleBonds cycleEnergy)
variable {r : ℕ} {y z : ℝ}


def test (N : ℕ) [NeZero N] (g a c z : ℝ) :=
    (g:ℂ) • count N + ((2*c^2:ℝ):ℂ) • budget N g a +
     (z:ℂ) • torque (generator N g) (count N)

theorem test_star : star (test N g a c z) = test N g a c z := by
  rw [test,star_add _ ((_ : ℂ) • torque _ _),star_add _ ((_ : ℂ) • budget _ _ _),
    star_smul _ (count N),star_smul _ (budget N g a),star_smul _ (torque _ _),
    count_star,budget_star,torque_star,Complex.star_def]
  simp only [Complex.conj_ofReal]

theorem double_test :
    ad (count N) (ad (count N) (test N g a c z)) =
      ((2*c^2:ℝ):ℂ) • ad (count N) (ad (count N) (budget N g a)) +
      (z:ℂ) • ad (count N) (ad (count N) (torque (generator N g) (count N))) := by
  have h : ad (count N) (count N) = 0 := by rw [ad_eq,sub_self]
  simp only [test,map_add,map_smul,h,Sharp.op_scale_zero,zero_add]

omit [NeZero N] in
theorem sym_scale (A B : Op N) (c : ℝ) :
    sym A ((c:ℂ) • B) = (c:ℂ) • sym A B := by
  rw [sym,GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,sym]
  module

omit [NeZero N] in
theorem sym_add (A B C : Op N) : sym A (B+C) = sym A B + sym A C := by
  simp only [sym,mul_add,add_mul]
  abel

theorem sym_test :
    sym (count N) (test N g a c z) =
      (g:ℂ) • sym (count N) (count N) +
      ((2*c^2:ℝ):ℂ) • sym (count N) (budget N g a) +
      (z:ℂ) • torque (generator N g) (count N * count N) := by
  rw [test,sym_add,sym_add,sym_scale,sym_scale,sym_scale,derivative_square]

namespace Interval
variable (p : Interval N r g a)
include p

theorem test_nn (hc : 1 ≤ c) (hz : |z| = c) (v : Space N) :
    0 ≤ expval (test N g a c z) v := by
  rw [test,form_add,form_add,expval_rsmul,expval_rsmul,expval_rsmul]
  have h := neg_le_abs (z*expval (torque (generator N g) (count N)) v)
  rw [abs_mul,hz] at h
  linarith only [h,p.drive v hc]

theorem test_error (hc : 1 ≤ c) (hz : |z| = c) (v : Space N) :
    -expval (ad (count N) (ad (count N) (test N g a c z))) v ≤
    expval (sym (count N) (((16*c^2:ℝ):ℂ) • reference N g a)) v := by
  rw [double_test,form_add,expval_rsmul,expval_rsmul,sym_scale,expval_rsmul]
  let A := ad (count N) (ad (count N) (budget N g a))
  let T := ad (count N) (ad (count N) (torque (generator N g) (count N)))
  have h₁ := neg_le_abs (expval A v)
  have h₂ := neg_le_abs (z*expval T v)
  rw [abs_mul,hz] at h₂
  have hd := p.double_noise v
  have he := p.double_energy v
  have h₃ := le_self_pow₀ hc (by decide : 2 ≠ 0)
  dsimp only [A,T] at h₁ h₂
  have hm := mul_le_mul_of_nonneg_right h₃
    (abs_nonneg (expval (ad (count N) (ad (count N)
      (torque (generator N g) (count N)))) v))
  linear_combination 2*c^2*h₁ + h₂ + hm + 2*c^2*he + c^2*hd + 16*c^2*p.weight v

theorem signed_moment (hc : 1 ≤ c) (hz : |z| = c) (v : Space N) :
    -(z*expval (torque (generator N g) (count N * count N)) v) ≤
      2 * ‖count N v‖ * (g * ‖count N v‖ + 10 * ‖budget N g a v‖ * c^2) := by
  have hj : star (((16*c^2:ℝ):ℂ) • reference N g a) =
      ((16*c^2:ℝ):ℂ) • reference N g a := by
    rw [star_smul _ (reference N g a),Complex.star_def,Complex.conj_ofReal,reference_star]
  have h := weighted_positive (count_star N) count_pos test_star hj
    (p.test_nn hc hz) (p.test_error hc hz) v
  rw [sym_test,form_add,form_add,expval_rsmul,expval_rsmul,expval_rsmul,expval_rsmul,
       sym_eval (count_star _) (budget_star _ _ _),sym,form_add,
       square_form (count_star _)] at h
  have he : (⟪count N v,budget N g a v⟫_ℂ).re ≤ ‖count N v‖ * ‖budget N g a v‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hj' := (p.comparison v).trans ((Radius.eval_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (count_norm v) (norm_nonneg _)))
  linear_combination h + 4*c^2*he + 16*c^2*hj'

theorem moment (hc : 1 ≤ c) (v : Space N) :
    c * |expval (torque (generator N g) (count N * count N)) v| ≤
      2 * ‖count N v‖ * (g * ‖count N v‖ + 10 * ‖budget N g a v‖ * c^2) := by
  have hc' := zero_lt_one.trans_le hc
  have hb := p.signed_moment hc (abs_of_pos hc') v
  have ha := p.signed_moment hc (z:=-c) (by rw [abs_neg,abs_of_pos hc']) v
  rw [neg_mul,neg_neg] at ha
  conv_lhs => rw [←abs_of_pos hc',←abs_mul]
  exact abs_le.mpr ⟨neg_le.mp hb,ha⟩

end Interval
end Squeezing.WeakAxis
