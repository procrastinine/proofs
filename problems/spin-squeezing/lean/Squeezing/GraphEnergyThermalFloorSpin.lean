module

public import Squeezing.GraphEnergyRadialProjection
public import Squeezing.GraphDynamicsWeight
public import Squeezing.FieldGroundRotational

@[expose] public section

/-!
# Collective spin on the low Casimir sectors

The projection onto total spin squared at most sixteen times the
number of sites commutes with all three spin generators. Each
generator restricted to this projection has norm at most four
times the square root of the volume.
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


def indicator (N l : ℕ) := if GraphSpin.value N l / N ≤ 16 then (1:ℝ) else 0

theorem short_weight (N : ℕ) : shortProj N 16 = GraphDynamics.weight N (indicator N) := by
  rw [shortProj,GraphDynamics.weight,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun l _ => ?_
  unfold indicator
  split <;> simp
  exact (zero_smul ℂ (GraphSpin.P N l.val)).symm

theorem short_star (N : ℕ) : star (shortProj N 16) = shortProj N 16 := by
  rw [short_weight]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (weight_symm _ _)

theorem short_commute (h : Commute (casimir N) A) : Commute (shortProj N 16) A := by
  rw [short_weight]
  exact weight_commute _ h

theorem short_rotational (N : ℕ) : Rotational (shortProj N 16) :=
  ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (short_star _),
    short_commute (Rotational.total_spin N).x,short_commute (Rotational.total_spin N).y,
    short_commute (Rotational.total_spin N).z⟩

theorem short_square (N : ℕ) : shortProj N 16 * shortProj N 16 = shortProj N 16 := by
  rw [short_weight]
  apply ContinuousLinearMap.ext
  intro w
  rw [mul_apply_eq_comp]
  rw [←GraphSpin.P_expand w]
  simp only [map_sum,weight_P,map_smul]
  refine sum_congr rfl fun l _ => ?_
  unfold indicator
  split <;> simp

theorem short_norm (N : ℕ) : ‖shortProj N 16‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul,short_weight]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_weight,GraphDynamics.moment,←GraphDynamics.resolution w]
  refine sum_le_sum fun l _ => ?_
  unfold indicator
  split <;> simp

theorem casimir_short (hn : 0 < N) (w : Space N) :
    expval (casimir N) (shortProj N 16 w) ≤ 16*N*‖w‖^2 := by
  have he : expval (casimir N) (shortProj N 16 w) =
      expval (casimir N * shortProj N 16) w := by
    have hs : (shortProj N 16).toLinearMap.IsSymmetric := (short_rotational N).symmetric
    rw [expval,expval,hs.apply_clm,←mul_apply_eq_comp,←mul_apply_eq_comp,
      (short_commute (Commute.refl (casimir N))).eq,mul_assoc,short_square]
  rw [he,shortProj,mul_sum,eval_sum,←Radial.resolution w,mul_sum]
  refine sum_le_sum fun l _ => ?_
  split
  · rename_i h
    rw [casimir_P,expval,smul_apply,re_smul,←expval,Radial.projection_mass]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : (0:ℝ)<N)).mp h)
      (sq_nonneg _)
  simp [expval]
  positivity

theorem short_component (hn : 0 < N) (T : Op N)
    (h : ∀ v, ‖T v‖^2 ≤ expval (casimir N) v) :
    ‖T * shortProj N 16‖ ≤ 4*Real.sqrt N := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_apply_eq_comp,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  apply ((h _).trans (casimir_short hn w)).trans_eq
  norm_num

theorem short_x (hn : 0 < N) : ‖jx N * shortProj N 16‖ ≤ 4*Real.sqrt N := by
  apply short_component hn
  intro w
  rw [FieldGround.casimir_form]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem short_y (hn : 0 < N) : ‖jy N * shortProj N 16‖ ≤ 4*Real.sqrt N := by
  apply short_component hn
  intro w
  rw [FieldGround.casimir_form]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

end Squeezing.GraphEnergy.ThermalFloor
