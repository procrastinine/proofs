module

public import Squeezing.GraphEnergyClippedPathCycle
public import Squeezing.RadiusGrowth

@[expose] public section

/-!
# Free polarized evolution on the nearest-neighbor periodic chain
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {g c h t a : ℝ} {v w : Space N}


def kinetic (N : ℕ) [NeZero N] : Op N :=
  ∑ i : Fin N, GraphSpin.singlet i (i+1)

def axial (N : ℕ) [NeZero N] : Op N :=
  ∑ i : Fin N, site Z i * site Z (i+1)

def generator (N : ℕ) [NeZero N] (g : ℝ) : Op N :=
  kinetic N + (g:ℂ) • axial N

open GraphEnergy.Clipped.Path (cycleBonds cycleEnergy)

theorem kinetic_eval (v : Space N) :
    expval (kinetic N) v = cycleEnergy v := by
  simp only [kinetic,eval_sum,cycleEnergy,Radius.separation,GraphSpin.singlet_form]

theorem kinetic_nn (v : Space N) : 0 ≤ expval (kinetic N) v := by
  rw [kinetic_eval]
  exact Clipped.Path.cycleEnergy_nn v

theorem axial_eval (v : Space N) :
    expval (axial N) v = cycleBonds v 0 1 := by
  simp only [axial,eval_sum,cycleBonds,Clipped.Path.field_z]

theorem generator_eval (v : Space N) (g : ℝ) :
    expval (generator N g) v = expval (kinetic N) v + g * expval (axial N) v := by
  rw [generator,form_add,expval_rsmul]

theorem kinetic_star (N : ℕ) [NeZero N] : star (kinetic N) = kinetic N := by
  rw [kinetic,star_sum_op]
  refine sum_congr rfl fun i _ => ?_
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (GraphSpin.singlet_rotational i (i+1)).symmetric

theorem axial_star (N : ℕ) [NeZero N] : star (axial N) = axial N := by
  rw [axial,star_sum_op]
  apply sum_congr rfl
  intro i _
  rw [star_mul (site Z i) (site Z (i+1)),z_axis.site_star,z_axis.site_star,
      (parallel Z _ _).eq]

theorem generator_star (N : ℕ) [NeZero N] (g : ℝ) :
    star (generator N g) = generator N g := by
  rw [generator,star_add _ ((g:ℂ) • axial N),star_smul _ (axial N),kinetic_star,
    axial_star,Complex.star_def,Complex.conj_ofReal]

theorem kinetic_plus (N : ℕ) [NeZero N] : kinetic N (plusX N) = 0 := by
  rw [kinetic,sum_apply]
  apply sum_eq_zero
  intro i _
  rw [GraphSpin.singlet_apply,show permute (Equiv.swap i (i+1)) (plusX N) =
    plusX N from rfl,sub_self,smul_zero]

theorem generator_plus (N : ℕ) [NeZero N] (g : ℝ) :
    generator N g (plusX N) = (g:ℂ) • axial N (plusX N) := by
  rw [generator,add_apply,kinetic_plus,zero_add,smul_apply]

end Squeezing.WeakAxis
