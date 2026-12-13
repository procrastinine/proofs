module

public import Squeezing.GraphEnergyThermalFloorSpin
public import Squeezing.GraphEnergyThermalFloorBand
public import Squeezing.SpectrumSpin

@[expose] public section

/-!
# The simultaneous cutoff nearly commutes with transverse spin

The raising operator changes the input charge by exactly one.
After restricting to short spins the norm of the raising operator
is of order the square root of the volume, cancelling the small
difference of the axial multiplier across that step.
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

open RotationSpectrum
variable {N : ℕ} {σ A B : Op N} {K c q u v : ℝ}


def window (N : ℕ) := shortProj N 16 * band N

theorem short_band (N : ℕ) : Commute (shortProj N 16) (band N) :=
  Rotational.commute_profile (short_rotational N).z _

theorem window_star (N : ℕ) : star (window N) = window N := by
  rw [window,star_mul,band_star,short_star,(short_band N).eq]

theorem window_norm (N : ℕ) : ‖window N‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul (short_norm _) (band_norm _)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem window_charge (N : ℕ) : Commute (window N) (jz N) :=
  (short_rotational N).z.mul_left (band_charge N)

theorem short_ladder (N : ℕ) : Commute (shortProj N 16) (Spin.bare N) :=
  (short_rotational N).x.add_right (commute_scale (short_rotational N).y _)

theorem ladder_norm (hn : 0 < N) :
    ‖Spin.bare N * shortProj N 16‖ ≤ 8*Real.sqrt N := by
  rw [Spin.bare,add_mul,scalar_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  linarith only [short_x hn,short_y hn]

theorem ladder_shift (N : ℕ) :
    band N*Spin.bare N - Spin.bare N*band N = Spin.bare N*difference N := by
  obtain ⟨b,t,he⟩ := eigenbasis _ (Axial.spin_ladder N).symmetric
  have hu (i) : jz N (Spin.bare N (b i)) = ((t i+1:ℝ):ℂ) • Spin.bare N (b i) := by
    have hh : jz N (Spin.bare N (b i)) =
        Spin.bare N (jz N (b i)) + Spin.bare N (b i) :=
      (Axial.spin_ladder N).raise_apply _
    rw [hh,he,map_smul,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul]
  apply Velocity.on_basis b
  intro i
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,
    band,difference,Axial.profile_eigen _ (hu i),
    Axial.profile_eigen _ (he i),Axial.profile_eigen _ (he i),
    map_smul,map_smul,←sub_smul,Complex.ofReal_sub]

theorem ladder_commutator (hn : 0 < N) :
    ‖window N*Spin.bare N - Spin.bare N*window N‖ ≤ 128 := by
  rw [window,←mul_assoc (Spin.bare N),←(short_ladder N).eq,mul_assoc,mul_assoc,←mul_sub,
    ladder_shift,←mul_assoc,(short_ladder N).eq]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul (ladder_norm hn) (difference_norm hn)
    (norm_nonneg _) (by positivity)).trans_eq
  rw [step]
  field_simp
  norm_num

theorem window_commutator (hn : 0 < N) :
    ‖window N*jy N - jy N*window N‖ ≤ 128 := by
  let C := window N*Spin.bare N - Spin.bare N*window N
  have he : C + star C = (2*Complex.I) • (window N*jy N - jy N*window N) := by
    unfold C
    rw [star_sub (window N*Spin.bare N) (Spin.bare N*window N),star_mul,star_mul,window_star,Spin.bare_star,Spin.bare,
      mul_add,add_mul,mul_sub _ (jx N),sub_mul,mul_scalar,scalar_mul]
    module
  have hh := (norm_add_le C (star C)).trans (add_le_add (ladder_commutator hn)
    ((Magnet.star_norm C).le.trans (ladder_commutator hn)))
  rw [he,norm_smul,norm_mul,Complex.norm_I,mul_one] at hh
  norm_num at hh
  linarith only [hh]

end Squeezing.GraphEnergy.ThermalFloor
