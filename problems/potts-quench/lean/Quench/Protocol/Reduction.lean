module

public import Quench.Protocol.Components

/-!
# Purifications and their normalized left states

The two identities needed of a reduction are homogeneity and the
parallelogram identity for each diagonal matrix element. Both follow
from a sum of squares in the ordinary column representation. At the
zero vector the choice of normalized state is immaterial.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

structure Reduction (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  state : E → Density H
  scale : ∀ v (z : ℂ) x, ‖z • v‖^2 * (state (z • v)).diagonal x =
    ‖z‖^2 * (‖v‖^2 * (state v).diagonal x)
  parallelogram : ∀ v w x, ‖v+w‖^2 * (state (v+w)).diagonal x +
    ‖v-w‖^2 * (state (v-w)).diagonal x =
    2 * (‖v‖^2 * (state v).diagonal x + ‖w‖^2 * (state w).diagonal x)

abbrev Columns (K H : Type*) := PiLp 2 (fun _ : K => H)

variable {K E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Columns
variable [Fintype K] [FiniteDimensional ℂ H]

theorem reduced_state (ρ : Density H) (v : Columns K H) :
    ∃ σ : Density H, ∀ x, ‖v‖^2 * σ.diagonal x = ∑ k, ‖⟪x,v k⟫_ℂ‖^2 := by
  by_cases h : v = 0
  · exact ⟨ρ,fun x => by simp [h]⟩
  have hp := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  let w := fun _ : K => (‖v‖^2)⁻¹
  have hw : ∑ k, w k * ‖v k‖^2 = 1 := by
    unfold w
    rw [← Finset.mul_sum,← PiLp.norm_sq_eq_of_L2,inv_mul_cancel₀ hp]
  obtain ⟨σ,hσ⟩ := State.of_frame w (fun k => v k)
    (fun k => inv_nonneg.mpr (sq_nonneg _)) hw
  refine ⟨σ,fun x => ?_⟩
  rw [hσ]
  unfold w
  rw [← Finset.mul_sum,mul_inv_cancel_left₀ hp]

def columnReduction (K : Type*) [Fintype K] (ρ : Density H) : Reduction (Columns K H) H where
  state v := (reduced_state ρ v).choose
  scale v z x := by
    rw [(reduced_state ρ (z • v)).choose_spec,(reduced_state ρ v).choose_spec]
    simp only [PiLp.smul_apply,inner_smul_right,norm_mul,mul_pow,Finset.mul_sum]
  parallelogram v w x := by
    rw [(reduced_state ρ (v+w)).choose_spec,(reduced_state ρ (v-w)).choose_spec,
      (reduced_state ρ v).choose_spec,(reduced_state ρ w).choose_spec]
    simp only [PiLp.add_apply,PiLp.sub_apply,inner_add_right,inner_sub_right,
      ← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => parallelogram_law_with_norm ℂ _ _

theorem columnReduction_diagonal (ρ : Density H) (v : Columns K H) (x : H) :
    ‖v‖^2 * ((columnReduction K ρ).state v).diagonal x = ∑ k, ‖⟪x,v k⟫_ℂ‖^2 :=
  (reduced_state ρ v).choose_spec x

end Columns

namespace Reduction

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S : Reduction E H)
    (ρ : Density H)

def cost (v : E) := ‖v‖^2 * (S.state v).relative ρ

theorem cost_smul (v : E) (z : ℂ) : S.cost ρ (z • v) = ‖z‖^2 * S.cost ρ v := by
  rw [cost,cost,← mul_assoc,norm_smul,mul_pow]
  by_cases h : ‖z‖^2 * ‖v‖^2 = 0
  · simp [h]
  refine congrArg (_ * ·) (State.relative_eq_of_diagonal ρ fun x => ?_)
  have hh := S.scale v z x
  rw [norm_smul,mul_pow,← mul_assoc (‖z‖^2) _ _] at hh
  exact mul_left_cancel₀ h hh

theorem cost_neg (v : E) : S.cost ρ (-v) = S.cost ρ v := by
  simpa using S.cost_smul ρ v (-1)

variable {ρ}

theorem cost_add [FiniteDimensional ℂ H] (hρ : ρ.Faithful) (v w : E) :
    S.cost ρ (v+w) ≤ 2 * (S.cost ρ v + S.cost ρ w) +
      2 * (‖v‖^2 + ‖w‖^2) * Real.log 2 := by
  have h := State.component_le (A := S.state (v+w)) (B := S.state (v-w))
    (C := S.state v) (D := S.state w) hρ
    (sq_nonneg ‖v+w‖) (sq_nonneg ‖v-w‖)
    (show 0 ≤ 2*‖v‖^2 by positivity) (show 0 ≤ 2*‖w‖^2 by positivity)
    (by linarith [parallelogram_law_with_norm ℂ v w])
    (fun x => by linarith [S.parallelogram v w x])
  unfold cost
  linarith

theorem cost_sub [FiniteDimensional ℂ H] (hρ : ρ.Faithful) (v w : E) :
    S.cost ρ (v-w) ≤ 2 * (S.cost ρ v + S.cost ρ w) +
      2 * (‖v‖^2 + ‖w‖^2) * Real.log 2 := by
  simpa [sub_eq_add_neg,S.cost_neg] using S.cost_add hρ v (-w)

end Reduction

end Quench.Protocol
end
