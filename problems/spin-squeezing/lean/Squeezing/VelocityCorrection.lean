module

public import Squeezing.VelocityReadout
public import Squeezing.SpectrumLocalSpin
public import Squeezing.WardAbsoluteThermal

@[expose] public section

/-!
# Dynamic estimates for the radial correction

The corrected operator is a polynomial of degree three. Its increment
therefore satisfies the same type of estimates as the uncorrected one,
with enlarged local constants. In particular no expansion of the increment
is needed when interchanging it with the adjoint spin.
-/

noncomputable section
namespace Squeezing.Velocity
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum RotationSpectrum.Radius RotationSpectrum.Spin Filter
open scoped Topology

variable {α : Type*} {l : Filter α} {N : α → ℕ}
  {H A : ∀ i, Op (N i)} {R t : α → ℝ} {k : ℕ} {β K C : ℝ}

namespace OrderedPath

variable (p : OrderedPath l H A R t k K C β)
include p

theorem corrected_local :
    ∀ᶠ i in l, Average (correct (A i)) (k+(k+k)) (correctedBudget C) (R i^2) := by
  filter_upwards [p.average,p.adjoint] with i ai bi
  exact correction ai bi (sq_pos_of_pos (p.scale i))

theorem corrected_adjoint :
    ∀ᶠ i in l, Average (star (correct (A i))) (k+(k+k)) (correctedBudget C) (R i^2) := by
  simp only [adjoint_correct]
  exact p.reversed.corrected_local

theorem corrected_speed :
    ∀ᶠ i in l, Speed (H i) (jump (H i) (correct (A i)) (R i) (t i)) β
      (speedCost (k+(k+k)) K (2*correctedBudget C) β) := by
  filter_upwards [p.energy,p.corrected_local,p.corrected_adjoint,p.time] with i ei ai bi ti
  exact jump_speed (p.hermitian i) (ei.grow (by omega) le_rfl le_rfl) ai bi (p.scale i) p.temp ti

theorem corrected_cap :
    ∀ᶠ i in l, ‖jump (H i) (correct (A i)) (R i) (t i)‖ ≤
      R i/t i * (2*correctedBudget C) := by
  filter_upwards [p.corrected_local,p.time] with i ai ti
  exact (jump_norm (p.hermitian i) (p.scale i) ti).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Expansion.norm ai)
      (by norm_num)) (div_pos (p.scale i) ti).le)

theorem corrected_cross : Tendsto (fun i => thermal (H i)
    (star (A i)*jump (H i) (correct (A i)) (R i) (t i) -
      jump (H i) (correct (A i)) (R i) (t i)*star (A i)) β) l (𝓝 0) := by
  let D := max C (correctedBudget C)
  have hh := crossed_limit (k:=k+(k+k)) (C:=D) (K:=K) (x:=fun _ => 0) (y:=fun _ => 0)
    (A:=fun i => correct (A i)) (B:=fun i => star (A i))
    (Eventually.of_forall p.hermitian)
    (p.energy.mono fun _ hi => hi.grow (by omega) le_rfl le_rfl)
    (p.corrected_local.mono fun i hi => hi.larger le_rfl (le_max_right _ _) (sq_pos_of_pos (p.scale i)))
    (p.corrected_adjoint.mono fun i hi => hi.larger le_rfl (le_max_right _ _) (sq_pos_of_pos (p.scale i)))
    (p.adjoint.mono fun i hi => hi.larger (by omega) (le_max_left _ _) (sq_pos_of_pos (p.scale i)))
    (p.reversed.adjoint.mono fun i hi =>
      hi.larger (by omega) (le_max_left _ _) (sq_pos_of_pos (p.scale i)))
    (Eventually.of_forall p.scale) p.temp p.waiting p.early
    (Eventually.of_forall fun _ => Set.left_mem_uIcc)
    (Eventually.of_forall fun _ => Set.left_mem_uIcc)
  simpa only [translate_zero] using! hh

theorem corrected_difference : Tendsto (fun i =>
    thermal (H i) (star (correct (A i))-star (A i)) β) l (𝓝 0) := by
  have hh := p.reverse_order.const_mul (‖(2:ℂ)⁻¹‖*C)
  rw [mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => thermal_nonneg) ?_ hh
  filter_upwards [p.adjoint] with i ai
  rw [adjoint_correct,correct,factor,star_star,mul_add,mul_one,add_sub_cancel_left,
    smul_right,thermal_smul (p.hermitian i),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((thermal_mul (p.hermitian i)).trans
    (mul_le_mul_of_nonneg_right (Expansion.norm ai) thermal_nonneg)) (norm_nonneg _)

theorem corrected_left : Tendsto (fun i => thermal (H i)
    ((star (correct (A i))-star (A i))*jump (H i) (correct (A i)) (R i) (t i)) β) l (𝓝 0) := by
  refine Speed.right_limit (M:=correctedBudget C + C) p.corrected_speed ?_ p.corrected_difference
  filter_upwards [p.corrected_adjoint,p.adjoint] with i ai bi
  exact (norm_sub_le _ _).trans (add_le_add (Expansion.norm ai) (Expansion.norm bi))

theorem corrected_radial : Tendsto (fun i => thermal (H i)
    (jump (H i) (correct (A i)) (R i) (t i)*(1-star (A i)*A i)) β) l (𝓝 0) := by
  refine Speed.left_limit (M:=1+(2*C*C+localRate (k+k) K (2*C*C))) p.corrected_speed ?_ p.order
  filter_upwards [p.energy,p.average,p.adjoint] with i ei ai bi
  exact radius_work (p.hermitian i) ei ai bi

end OrderedPath
end Squeezing.Velocity
