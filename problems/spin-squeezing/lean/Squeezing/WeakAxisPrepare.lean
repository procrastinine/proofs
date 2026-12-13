module

public import Squeezing.WeakAxisAlgebra
public import Squeezing.WeakAxisTilt

@[expose] public section

/-!
# Weighting excitation and exchange on the same state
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


theorem count_kinetic_bound (v : Space N) :
    expval (kinetic N) v ≤ expval (count N * kinetic N) v := by
  rw [kinetic,mul_sum,eval_sum,eval_sum]
  apply sum_le_sum
  intro i _
  let S := GraphSpin.singlet i (i+1)
  have hs : star S = S := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (GraphSpin.singlet_rotational i (i+1)).symmetric
  have h : Commute S (count N) := by
    have ha : ad (count N) S = 0 := by
      rw [count_ad,ad_eq,show S * jx N = jx N * S from
        (GraphSpin.singlet_rotational i (i+1)).x.eq,sub_self,neg_zero]
    exact (show Commute (count N) S from sub_eq_zero.mp ha).symm
  have e : S * count N * S = count N * S := by
    rw [h.eq,mul_assoc,show S*S=S from GraphSpin.singlet_idem _ _]
  have hp := count_nn (S v)
  rw [←sandwich_eval hs,e] at hp
  rw [GraphSpin.singlet_form]
  exact hp

theorem reference_sym (v : Space N) (g a : ℝ) :
    expval (sym (count N) (reference N g a)) v =
        2*expval (count N * kinetic N) v + 4*g*a*expval (count N) v := by
  simp only [sym,reference,add_mul,mul_add,GibbsSymmetry.scalar_mul,
      GibbsSymmetry.mul_scalar,mul_one,one_mul,(comm_count N).eq,form_add,expval_rsmul]
  ring

theorem torque_star (g : ℝ) :
    star (torque (generator N g) (count N)) = torque (generator N g) (count N) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (torque_symmetric
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (generator_star _ _))
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (count_star _)))

namespace Interval
variable (p : Interval N r g a)
include p

theorem weight (v : Space N) :
    g * expval (count N) v + expval (reference N g a) v ≤
      expval (sym (count N) (reference N g a)) v := by
  rw [reference_sym,reference_eval]
  have hg := p.positive
  have ha := zero_lt_one.trans_le p.large
  have hd : 0 ≤ expval (count N) v := (sq_nonneg _).trans (count_nn v)
  linear_combination 2*count_kinetic_bound v + kinetic_nn v +
    (2*g*a)*count_nn v + (g*expval (count N) v)*p.large + (g*a)*hd

theorem bound_difference (v : Space N) :
    |g*(expval (axial N) v - expval (planeY N) v)| ≤
       g*expval (count N) v + expval (reference N g a) v := by
  have hg := p.positive
  rw [count_eval]
  exact abs_le.mpr ⟨by linear_combination 2*p.lower_z v + g*p.plane_sum v + g*sq_nonneg ‖v‖,
    by linear_combination 2*p.lower_y v + g*p.plane_sum v + g*sq_nonneg ‖v‖⟩

theorem double_energy (v : Space N) :
    |expval (ad (count N) (ad (count N) (budget N g a))) v| ≤
       4 * (g*expval (count N) v + expval (reference N g a) v) := by
  rw [double_budget,expval_rsmul,eval_sub,mul_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_mul_of_nonneg_left (p.bound_difference v) (by norm_num)

theorem drive (v : Space N) (hc : 1 ≤ c) :
    c * |expval (torque (generator N g) (count N)) v| ≤
      g*expval (count N) v + 2*c^2*expval (budget N g a) v := by
  have hc' := zero_lt_one.trans_le hc
  rw [derivative_count,expval_rsmul,←abs_of_pos hc',←abs_mul,←mul_assoc,abs_of_pos hc']
  exact p.trade v hc

theorem double_noise (v : Space N) :
    |expval (ad (count N) (ad (count N) (torque (generator N g) (count N)))) v| ≤
       8 * (g*expval (count N) v + expval (reference N g a) v) := by
  rw [double_flow,show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,expval_rsmul,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),derivative_count,expval_rsmul]
  have hg := p.positive
  linear_combination 4*p.rough v + 4*g*le_trans (sq_nonneg _) (count_nn v)

end Interval

end Squeezing.WeakAxis
