module

public import Squeezing.WeakAxisForms

@[expose] public section

/-!
# Commutators with the number of reversed spins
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


open WeightedTorque (ad_left)

theorem invariant (N : ℕ) [NeZero N] : Rotational (kinetic N) := by
  have he : kinetic N = GraphSpin.network (fun i : Fin N => i) (fun i => i+1)
      (fun i => 1) := by simp [kinetic,GraphSpin.network]
  rw [he]
  exact GraphSpin.network_rotational _ _ _

omit [NeZero N] in
theorem count_ad (L : Op N) : ad (count N) L = -ad (jx N) L := by
  rw [count,Radius.M,Radius.number_eq]
  simp only [ad_eq,add_mul,sub_mul,mul_add,mul_sub,GibbsSymmetry.scalar_mul,
    GibbsSymmetry.mul_scalar,one_mul,mul_one]
  abel

theorem comm_count (N : ℕ) [NeZero N] : Commute (count N) (kinetic N) := by
  have h : ad (count N) (kinetic N) = 0 := by
    rw [count_ad,ad_eq,(invariant N).x.eq,sub_self,neg_zero]
  exact sub_eq_zero.mp h

theorem ad_axial (N : ℕ) [NeZero N] : ad (count N) (axial N) = I • mixed N := by
  rw [count_ad]
  simp only [axial,mixed,map_sum,ad_mul,←sum_neg_distrib,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [show ad (jx N) (site Z i) = -(I • site Y i) from (site_relations i).xz,
      show ad (jx N) (site Z (i+1)) = -(I • site Y (i+1)) from (site_relations _).xz]
  simp only [←scale_neg,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar]
  module

theorem ad_planar (N : ℕ) [NeZero N] : ad (count N) (planeY N) = -(I • mixed N) := by
  rw [count_ad]
  congr 1
  simp only [planeY,mixed,map_sum,ad_mul,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [show ad (jx N) (site Y i) = I • site Z i from (site_relations i).xy,
      show ad (jx N) (site Y (i+1)) = I • site Z (i+1) from (site_relations _).xy]
  simp only [GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar]
  module

theorem ad_mixed (N : ℕ) [NeZero N] :
    ad (count N) (mixed N) = -(I • ((2:ℂ) • (axial N-planeY N))) := by
  have hz (i : Fin N) : ad (jx N) (site Z i) = -(I • site Y i) := (site_relations i).xz
  have hy (i : Fin N) : ad (jx N) (site Y i) = I • site Z i := (site_relations i).xy
  rw [count_ad]
  congr 1
  simp only [mixed,axial,planeY,map_sum,map_add,ad_mul,hz,hy,←sum_sub_distrib,smul_sum,
    ←scale_neg,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar]
  apply sum_congr rfl
  intro i _
  module

theorem derivative_count (N : ℕ) [NeZero N] (g : ℝ) :
    torque (generator N g) (count N) = (g:ℂ) • mixed N := by
  have h : ad (count N) (kinetic N) = 0 := by rw [ad_eq,(comm_count N).eq,sub_self]
  change I • ad (generator N g) (count N) = _
  rw [ad_left,generator,map_add,h,zero_add,map_smul,ad_axial,smul_neg,
    smul_comm I (g:ℂ),smul_smul I I,Complex.I_mul_I,scale_neg]
  module

theorem derivative_square (N : ℕ) [NeZero N] (g : ℝ) :
    torque (generator N g) (count N * count N) =
      sym (count N) (torque (generator N g) (count N)) := by
  change I • ad (generator N g) _ = sym _ (I • ad (generator N g) _)
  rw [sym,ad_mul,smul_add,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,add_comm]

theorem double_flow (N : ℕ) [NeZero N] (g : ℝ) :
    ad (count N) (ad (count N) (torque (generator N g) (count N))) =
      (4:ℂ) • torque (generator N g) (count N) := by
  rw [derivative_count,map_smul,map_smul,ad_mixed,map_neg,map_smul,map_smul,
    map_sub,ad_axial,ad_planar]
  simp only [sub_neg_eq_add,smul_add,smul_comm I (2:ℂ),smul_smul I I,Complex.I_mul_I]
  module

theorem double_generator (N : ℕ) [NeZero N] (g : ℝ) :
    ad (count N) (ad (count N) (generator N g)) =
      ((2*g:ℝ):ℂ) • (axial N-planeY N) := by
  have h : ad (count N) (kinetic N) = 0 := by rw [ad_eq,(comm_count N).eq,sub_self]
  rw [generator,map_add,h,zero_add,map_smul,ad_axial,map_smul,map_smul,ad_mixed,smul_neg,
    smul_smul I I,Complex.I_mul_I]
  push_cast
  module

theorem double_budget (N : ℕ) [NeZero N] (g a : ℝ) :
    ad (count N) (ad (count N) (budget N g a)) =
      ((4*g:ℝ):ℂ) • (axial N-planeY N) := by
  rw [budget,map_add,map_smul,map_smul,ad_eq _ 1,mul_one,one_mul,sub_self,
    Sharp.op_scale_zero,add_zero,map_smul,double_generator]
  push_cast
  module

end Squeezing.WeakAxis
