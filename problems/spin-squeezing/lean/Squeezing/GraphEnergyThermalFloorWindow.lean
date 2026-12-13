module

public import Squeezing.GraphEnergyThermalFloorCommutator
public import Squeezing.WardPreparedMean

@[expose] public section

/-!
# A transverse estimate on the observed band

The charge norm on this band controls the transverse norm, apart
from an absolute commutator error. Its squared value divided by the
volume is exactly the invariant observable used in the Gibbs bound.
-/

noncomputable section
namespace Squeezing.GraphEnergy.ThermalFloor
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT Ward GraphDynamics GibbsSymmetry
open scoped InnerProductSpace
open Finset
open Gaussian (step step_pos step_sq step_normal)
open Radial (shortProj band cutoff)
open GraphSpin (P_commute P_idem P_hermitian P_mul casimir_P)

variable {N : ℕ} {σ A B : Op N} {K c q u v : ℝ}


theorem window_square (N : ℕ) :
    window N * window N = shortProj N 16 * (band N^2) := by
  rw [window,←sq,(short_band N).mul_pow,sq (shortProj N 16),short_square]

theorem observed_commutes (N : ℕ) : Commute (jz N)
    (shortProj N 16 * (band N ^ 2 * component Z (uniform N))) := by
  rw [component_uniform,←z_halfSpin]
  exact (short_rotational N).z.symm.mul_right
    (((band_charge N).symm.pow_right 2).mul_right
      (commute_scale ((Commute.refl _).pow_right 2) _))

theorem observed_eq (d : Density σ) :
    mean σ (shortProj N 16 * (band N ^ 2 * component Z (uniform N))) =
      prepared σ (window N*jz N)^2/N := by
  have hz : star (jz N) = jz N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (Axial.spin_ladder N).symmetric
  rw [prepared_sq d.positive,star_mul,window_star,hz,(window_charge N).symm.eq,
    ←sq,(window_charge N).mul_pow,sq (window N),window_square,
    component_uniform,←z_halfSpin,mul_scalar,mul_scalar,mean_scale,mul_assoc,inv_mul_eq_div]

theorem window_factor (N : ℕ) :
    (jy N * shortProj N 16)*inverseCharge N*(window N*jz N) = jy N * window N := by
  have hc : Commute (shortProj N 16) (inverseCharge N) :=
    Rotational.commute_profile (short_rotational N).z _
  rw [window,←mul_assoc,←mul_assoc,
    mul_assoc (jy N * shortProj N 16),hc.symm.eq,←mul_assoc (jy N * shortProj N 16),
    mul_assoc (jy N),short_square,mul_assoc (jy N * shortProj N 16),
    mul_assoc (jy N * shortProj N 16),inverse_band,mul_assoc]

theorem filtered_y (d : Density σ) (hn : 0 < N) :
    prepared σ (jy N * window N) ≤ 64*prepared σ (window N*jz N) := by
  have hh : ‖jy N * shortProj N 16 * inverseCharge N‖ ≤ 64 := by
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul (short_y hn) (inverse_norm hn)
      (norm_nonneg _) (by positivity)).trans_eq
    rw [step]
    field_simp
    norm_num
  rw [←window_factor]
  exact (prepared_mul d.positive).trans (mul_le_mul_of_nonneg_right hh prepared_nonneg)

theorem transverse_window (d : Density σ) (hn : 0 < N) :
    prepared σ (window N * jy N) ≤ 64*prepared σ (window N*jz N) + 128 := by
  have hh := ((le_abs_self _).trans
    (prepared_reverse (A:=window N*jy N) (B:=jy N*window N) d.positive)).trans
    ((prepared_le_norm d.positive d.trace).trans (window_commutator hn))
  linarith only [hh,filtered_y d hn]

end Squeezing.GraphEnergy.ThermalFloor
