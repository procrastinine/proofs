module

public import Squeezing.GraphEnergyRadialProjection

@[expose] public section

/-!
# Smooth removal of a neighborhood of zero charge

The multiplier has norm at most one. Its difference across one
charge step and its inverse-charge factor are both bounded by
sixteen divided by the square root of the volume.
-/

noncomputable section
namespace Squeezing.GraphEnergy.ThermalFloor
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT Ward GraphDynamics GibbsSymmetry
open scoped InnerProductSpace
open Finset
open Gaussian (step step_pos step_sq step_normal)
open Radial (shortProj band cutoff)
open GraphSpin (P_commute P_idem P_hermitian P_mul casimir_P)

variable {N : ℕ} {σ A B : Op N} {K c q u v : ℝ}


theorem profile_norm {F : ℝ → ℝ} (hK : 0 ≤ K) (h : ∀ t, |F t| ≤ K) :
    ‖Axial.profile N F‖ ≤ K := by
  apply ChainOperators.diagonal_norm _ _ hK
  intro x
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact h _

theorem band_norm (N : ℕ) : ‖band N‖ ≤ 1 := by
  apply profile_norm zero_le_one
  intro t
  rw [cutoff,abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

theorem band_star (N : ℕ) : star (band N) = band N :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (Axial.profile_symmetric _ _)

theorem band_charge (N : ℕ) : Commute (band N) (jz N) :=
  Axial.profile_charge _ _

theorem cutoff_lip (x y : ℝ) : |cutoff x-cutoff y| ≤ 16*|x-y| := by
  rw [cutoff,cutoff]
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  rw [sub_self,abs_zero]
  refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self,abs_zero,sub_sub_sub_cancel_right,←mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<16)]
  exact max_le (by positivity) (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (by norm_num))

def difference (N : ℕ) := Axial.profile N
  (fun t => cutoff (step N*(t+1))-cutoff (step N*t))

theorem difference_norm (hn : 0 < N) : ‖difference N‖ ≤ 16*step N := by
  have hs := step_pos hn
  apply profile_norm (by positivity)
  intro x
  apply (cutoff_lip _ _).trans_eq
  rw [mul_add,mul_one,add_sub_cancel_left,abs_of_pos hs]

def truncated (N : ℕ) (t : ℝ) :=
  if 1 ≤ 16*|step N*t| then t⁻¹ else 0

def inverseCharge (N : ℕ) := Axial.profile N (truncated N)

theorem inverse_norm (hn : 0 < N) : ‖inverseCharge N‖ ≤ 16*step N := by
  have hs := step_pos hn
  apply profile_norm (by positivity)
  intro t
  rw [truncated]
  split
  · rename_i ht
    rw [abs_mul,abs_of_pos hs,←mul_assoc] at ht
    have hu : 0 < |t| := pos_of_mul_pos_right (zero_lt_one.trans_le ht) (by positivity)
    rw [abs_inv,inv_le_iff_one_le_mul₀ hu]
    exact ht
  rw [abs_zero]
  positivity

theorem truncated_cancel (N : ℕ) (t : ℝ) :
    truncated N t * cutoff (step N*t) * t = cutoff (step N*t) := by
  rw [truncated]
  split
  · rename_i ht
    have h : t ≠ 0 := fun e => by norm_num [e] at ht
    rw [mul_comm _ (cutoff _),mul_assoc,inv_mul_cancel₀ h,mul_one]
  · rename_i ht
    have hh : 16*|step N*t|-1 ≤ 0 := sub_nonpos.mpr (not_le.mp ht).le
    rw [cutoff,max_eq_left ((min_le_right _ _).trans hh),mul_zero,zero_mul]

theorem inverse_band (N : ℕ) : inverseCharge N * band N * jz N = band N := by
  obtain ⟨b,t,he⟩ := eigenbasis _ (Axial.spin_ladder N).symmetric
  apply Velocity.on_basis b
  intro i
  rw [mul_apply_eq_comp,he,map_smul,mul_apply_eq_comp,inverseCharge,band,
    Axial.profile_eigen _ (he i),map_smul,Axial.profile_eigen _ (he i),smul_smul,smul_smul,
    ←Complex.ofReal_mul,←Complex.ofReal_mul]
  congr 2
  apply Eq.trans _ (truncated_cancel N (t i))
  ring

end Squeezing.GraphEnergy.ThermalFloor
