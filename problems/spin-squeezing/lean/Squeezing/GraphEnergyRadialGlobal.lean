module

public import Squeezing.GraphEnergyRadialDrift

@[expose] public section

/-!
# A direct comparison with the energy per spin
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField WeightedTorque
variable {P : Mat N} {u v : ℝ} {A B : Single} {w : Space N}

def energyDensity (P : Mat N) (u v : ℝ) : Op N :=
  (((N:ℝ)⁻¹:ℝ):ℂ) • coupling P u v

def uniformEnergy (N : ℕ) (u : ℝ) : Op N :=
  (u:ℂ) • (spinMean N X * spinMean N X + spinMean N Y * spinMean N Y)

theorem mean_product (A : Single) (N : ℕ) :
    spinMean N A * spinMean N A = (((N:ℝ)⁻¹:ℝ):ℂ) • component A (uniform N) := by
  rw [spinMean,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,component_uniform,sq]

theorem density_remainder (P : Mat N) (u v : ℝ) :
    energyDensity P u v - uniformEnergy N u =
      (((N:ℝ)⁻¹:ℝ):ℂ) • ((u:ℂ) • (component X (P-uniform N) + component Y (P-uniform N))
        + (v:ℂ) • component Z P) := by
  rw [energyDensity,generator,plane,uniformEnergy,mean_product,mean_product,
    sub_eq_add_neg P,component_add,component_neg,component_add,component_neg]
  module

theorem component_sum_norm (P : Mat N) (ha : Axis A) (w : Space N) :
    ‖component A P w‖ ≤ ∑ i, ‖row A (P i) w‖ := by
  rw [component_rows,sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_apply_eq_comp]
  exact site_contract ha i _

theorem density_le (P : Mat N) (hv : 0 ≤ v) (hj : v ≤ u) (w : Space N) :
    ‖(energyDensity P u v - uniformEnergy N u) w‖ ≤ u * overall P w := by
  rw [density_remainder,smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),overall,mul_left_comm u]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_apply]
  refine (norm_add_le _ _).trans ?_
  simp only [smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv,
    abs_of_nonneg (hv.trans hj),fluct,Finset.sum_add_distrib,add_apply]
  have ht := (norm_add_le _ _).trans (add_le_add (component_sum_norm (P-uniform N) x_axis w)
    (component_sum_norm (P-uniform N) y_axis w))
  rw [mul_add u]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (hv.trans hj))
    (mul_le_mul hj (component_sum_norm P z_axis w) (norm_nonneg _) (hv.trans hj))

theorem two_principals (u : ℝ) (i : Fin N) :
    principal u X i * spinMean N X + principal u Y i * spinMean N Y =
      site Z i * uniformEnergy N u := by
  rw [principal,principal,GibbsSymmetry.scalar_mul,GibbsSymmetry.scalar_mul,
    mul_assoc,mul_assoc,uniformEnergy,GibbsSymmetry.mul_scalar,mul_add]
  module

theorem site_density_le (P : Mat N) (hv : 0 ≤ v) (hj : v ≤ u) (i : Fin N) (w : Space N) :
    ‖(site Z i * uniformEnergy N u - site Z i * energyDensity P u v) w‖ ≤ u * overall P w := by
  rw [←mul_sub,mul_apply_eq_comp]
  refine (site_contract z_axis _ _).trans ?_
  rw [sub_apply,norm_sub_rev,←sub_apply]
  exact density_le P hv hj w


end Squeezing.GraphEnergy.Radial
