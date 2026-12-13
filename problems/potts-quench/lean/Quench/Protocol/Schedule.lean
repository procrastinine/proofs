module

public import Quench.Protocol.Backward

/-!
# Signed clocks and real interference

An offset is the difference of elapsed times in two experiments.
At each switch the inserted pulse of that duration changes field.
The final switch goes to the free field. Summing the scalar bounds
keeps the dependence on timing and field errors linear.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace
open Finset

variable {κ : Type*} [Fintype κ] {n : ℕ} {K : κ → ℝ} {b R D V : ℝ}
    {c d : ℕ → κ → ℝ}

def scheduleCost (c d : ℕ → κ → ℝ) (t u : ℕ → ℝ) (n : ℕ) :=
  (∑ i ∈ range n, (|u (i+1)| * ‖c (i+1)-d (i+1)‖ +
    |offset t u i| * ‖c (i+1)-c i‖)) + |offset t u n| * ‖c n‖

variable {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {v : Columns J H}
    {X : κ → H →ₗ[ℂ] H} (hX : ∀ j, (X j).IsSymmetric) (t u : ℕ → ℝ)

def trainEcho (ρ : Density H) (hX : ∀ j, (X j).IsSymmetric)
    (c : ℕ → κ → ℝ) (t : ℕ → ℝ) (v : Columns J H) (n : ℕ) :=
  ⟪pulse ρ LinearMap.IsSymmetric.zero (elapsed t n) v,train ρ hX c t v n⟫_ℂ

theorem backward_echo {x : ℕ → Columns J H}
    (hx : ∀ i < n, pulse ρ (field_symmetric hX (d (i+1))) (u (i+1)) (x i) = x (i+1))
    (hy : x n = pulse ρ LinearMap.IsSymmetric.zero (elapsed u n) v) :
    ⟪x 0,v⟫_ℂ = trainEcho ρ hX d u v n := by
  have he (i : ℕ) (hi : i ≤ n) : ⟪x i, train ρ hX d u v i⟫_ℂ = ⟪x 0,v⟫_ℂ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← hx i hi,train,LinearIsometryEquiv.inner_map_map]
      exact ih (Nat.le_of_succ_le hi)
  rw [← he n le_rfl,hy]
  rfl

theorem schedule_bound {x : ℕ → Columns J H} (h : SourceBound ρ X K b)
    (hc : SwitchBound c n R V) (hd : SwitchBound d n R V)
    (hv : ∀ i ≤ n, BoundedState ρ D (train ρ hX c t v i))
    (hb : ∀ i ≤ n, BoundedState ρ D (x i))
    (hx : ∀ i < n, pulse ρ (field_symmetric hX (d (i+1))) (u (i+1)) (x i) = x (i+1))
    (hy : x n = pulse ρ LinearMap.IsSymmetric.zero (elapsed u n) v) :
    ‖trainEcho ρ hX c t v n - trainEcho ρ hX d u v n‖ ≤
      switchScale K b R D / 2 * scheduleCost c d t u n := by
  let z := fun i => ⟪x i,pulse ρ (field_symmetric hX (c i)) (offset t u i)
    (train ρ hX c t v i)⟫_ℂ
  have hh := add_steps (n := n) (fun i => ‖z i-z 0‖)
    (fun i => |u (i+1)| * ‖c (i+1)-d (i+1)‖ + |offset t u i| * ‖c (i+1)-c i‖)
    (switchScale K b R D / 2) (fun i hi => by
      rw [add_comm ‖z i - z 0‖]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (z i) _).trans
        (add_le_add (schedule_step hX h (hc.strength _ hi) (hd.strength _ hi)
          (hc.strength _ hi.le) (hb _ hi.le) (hb _ hi) (hv _ hi.le)
          _ _ _ _ (offset_step t u i) (hx i hi)) le_rfl))
  rw [sub_self,norm_zero,zero_add] at hh
  have hz : z 0 = trainEcho ρ hX d u v n := by
    unfold z
    rw [show offset t u 0 = 0 by simp [offset,elapsed],pulse_zero]
    exact backward_echo hX u hx hy
  have hr := (norm_nonneg _).trans (hc.strength 0 (Nat.zero_le _))
  have hf := control_test hX h (a := 0) (by simpa using hr)
    (hc.strength _ le_rfl) (hb _ le_rfl) ((hv n le_rfl).mono (le_max_left _ _)) (offset t u n)
  have he : ⟪x n,pulse ρ (field_symmetric hX 0) (offset t u n)
      (train ρ hX c t v n)⟫_ℂ = trainEcho ρ hX c t v n := by
    rw [pulse_congr (field_symmetric hX 0) LinearMap.IsSymmetric.zero
      (show field X 0 = 0 by simp [field]),hy]
    have hu : elapsed u n = offset t u n + elapsed t n := by unfold offset; ring
    rw [hu,pulse_add,LinearIsometryEquiv.inner_map_map]
    rfl
  rw [he,zero_sub,norm_neg] at hf
  rw [← hz,scheduleCost,mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (z n) _).trans
    ((add_le_add hf hh).trans_eq (add_comm _ _))

theorem trainEcho_comparison (h : SourceBound ρ X K b)
    (hc : SwitchBound c n R V) (hd : SwitchBound d n R V)
    (hv : BoundedState ρ D v) :
    ‖trainEcho ρ hX c t v n - trainEcho ρ hX d u v n‖ ≤
      switchScale K b R (transportCap K b D R V) / 2 * scheduleCost c d t u n :=
  schedule_bound hX t u h hc hd (h.train hX t hc hv)
    (fun i _ => backward_bound hX u h hd (hv.free (elapsed u n)) i)
    (fun _ hi => backward_step hX u hi) (backward_last hX u)

end Quench.Protocol
end
