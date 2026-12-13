module

public import Quench.Protocol.Clock

/-!
# Bringing a test vector to an earlier switch

Reversing a bounded sequence preserves both its strength and its
variation. The backward test vectors have the same entropy bound
as forward trajectories, including after a free final evolution.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open Finset

def reverseSteps {α : Type*} (n : ℕ) (a : ℕ → α) (i : ℕ) := a (n-(i-1))

variable {κ : Type*} [Fintype κ] {n i : ℕ} {K : κ → ℝ} {b R D V : ℝ}
    {d : ℕ → κ → ℝ}

theorem SwitchBound.reverse (h : SwitchBound d n R V) : SwitchBound (reverseSteps n d) (n+1) R V where
  strength i _ := h.strength _ (Nat.sub_le _ _)
  variation := by
    rw [sum_range_succ']
    simp only [reverseSteps,Nat.add_sub_cancel,Nat.zero_sub,Nat.sub_zero,sub_self,
      norm_zero,add_zero]
    refine le_trans (le_of_eq ?_) h.variation
    rw [← sum_range_reflect (fun j => ‖d (j+1)-d j‖) n]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [norm_sub_rev,show n-1-i+1=n-i by omega,show n-1-i=n-(i+1) by omega]

variable {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {v : Columns J H}
    {X : κ → H →ₗ[ℂ] H} (hX : ∀ j, (X j).IsSymmetric) (u : ℕ → ℝ)

theorem BoundedState.free (hv : BoundedState ρ D v) (s : ℝ) :
    BoundedState ρ D (pulse ρ LinearMap.IsSymmetric.zero s v) := by
  have he := pulse_balance ρ LinearMap.IsSymmetric.zero hv.1 s
  simp only [State.expect,State.mean,LinearMap.zero_apply,inner_zero_right,
    Complex.zero_re,mul_zero,sum_const_zero,add_zero] at he
  exact ⟨by rw [LinearIsometryEquiv.norm_map,hv.1],he.trans_le hv.2⟩

def backward (ρ : Density H) (hX : ∀ j, (X j).IsSymmetric)
    (d : ℕ → κ → ℝ) (u : ℕ → ℝ) (v : Columns J H) (n i : ℕ) :=
  train ρ hX (reverseSteps n d) (fun k => -reverseSteps n u k) v (n-i)

theorem backward_last : backward ρ hX d u v n n = v := by simp [backward,train]

theorem backward_step (hi : i < n) :
    pulse ρ (field_symmetric hX (d (i+1))) (u (i+1))
      (backward ρ hX d u v n i) = backward ρ hX d u v n (i+1) := by
  rw [backward,show n-i = n-(i+1)+1 by omega,train]
  simp only [reverseSteps,Nat.add_sub_cancel,show n-(n-(i+1))=i+1 by omega]
  rw [← pulse_add,add_neg_cancel,pulse_zero]
  rfl

theorem backward_bound (h : SourceBound ρ X K b) (hd : SwitchBound d n R V)
    (hv : BoundedState ρ D v) (i : ℕ) :
    BoundedState ρ (transportCap K b D R V) (backward ρ hX d u v n i) :=
  h.train hX _ hd.reverse hv _ ((Nat.sub_le _ _).trans (Nat.le_succ _))

end Quench.Protocol
end
