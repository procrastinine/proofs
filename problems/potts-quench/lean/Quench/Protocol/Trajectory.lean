module

public import Quench.Protocol.Interchange

/-!
# Displacement over a full trajectory

For two trajectories the squared distance accumulates the integrated
difference of their fields. For a single trajectory a pulse initially
applied in the preparing field may be moved to the end and changed
to the free field. This costs the total variation in place of the
integrated difference. Both conclusions are uniform over step count.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open Finset

theorem add_steps {n : ℕ} (d r : ℕ → ℝ) (K : ℝ)
    (h : ∀ i < n, d (i+1) ≤ d i + K*r i) :
    d n ≤ d 0 + K * ∑ i ∈ range n, r i := by
  rw [add_comm,← sub_le_iff_le_add,← sum_range_sub d,mul_sum]
  exact sum_le_sum fun i hi =>
    sub_le_iff_le_add.mpr (by rw [add_comm (K * r i)]; exact h i (mem_range.mp hi))

variable {κ : Type*} [Fintype κ] {K : κ → ℝ} {b R D V : ℝ}
    {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {v w : Columns J H}
    {X : κ → H →ₗ[ℂ] H} (hX : ∀ j, (X j).IsSymmetric)
    {c d : ℕ → κ → ℝ} (t : ℕ → ℝ) {n : ℕ}

def integratedChange (c d : ℕ → κ → ℝ) (t : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, |t (i+1)| * ‖c (i+1)-d (i+1)‖

theorem trajectory_distance (h : SourceBound ρ X K b)
    (hc : SwitchBound c n R V) (hd : SwitchBound d n R V)
    (hv : BoundedState ρ D v) (hw : BoundedState ρ D w) :
    ‖train ρ hX c t v n - train ρ hX d t w n‖^2 ≤ ‖v-w‖^2 +
      stepScale K b R (transportCap K b D R V) * integratedChange c d t n := by
  apply add_steps (fun i => ‖train ρ hX c t v i - train ρ hX d t w i‖^2)
    (fun i => |t (i+1)| * ‖c (i+1)-d (i+1)‖)
  intro i hi
  rw [train,train,← mul_assoc]
  exact control_step hX h (hc.strength _ hi) (hd.strength _ hi)
    (h.train hX t hc hv i hi.le) (h.train hX t hd hw i hi.le) _

def insertionScale (K : κ → ℝ) (b R D V : ℝ) :=
  switchScale K b R D * (V+R)

theorem pulse_congr {S T : H →ₗ[ℂ] H} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (he : S = T) (s : ℝ) (v : Columns J H) : pulse ρ hS s v = pulse ρ hT s v := by
  subst T
  rfl

theorem insertion_distance (h : SourceBound ρ X K b) (hc : SwitchBound c n R V)
    (hv : ∀ i ≤ n, BoundedState ρ D (train ρ hX c t v i))
    (hw : ∀ i ≤ n, BoundedState ρ D (train ρ hX c t w i)) (s : ℝ) :
    ‖pulse ρ LinearMap.IsSymmetric.zero s (train ρ hX c t v n) - train ρ hX c t w n‖^2 ≤
      ‖pulse ρ (field_symmetric hX (c 0)) s v - w‖^2 + insertionScale K b R D V * |s| := by
  let r := fun i => ‖pulse ρ (field_symmetric hX (c i)) s (train ρ hX c t v i) -
    train ρ hX c t w i‖^2
  have hu := add_steps (n := n) r (fun i => ‖c (i+1)-c i‖)
    (switchScale K b R D * |s|) (fun i hi =>
      control_interchange hX h (hc.strength _ hi) (hc.strength _ hi.le)
        (hv i hi.le) (hw i hi.le) s (t (i+1)))
  have hr := (norm_nonneg _).trans (hc.strength 0 (Nat.zero_le _))
  have hk := h.switchScale_nonnegative hr ((hv 0 (Nat.zero_le _)).nonnegative h.faithful)
  have hh := control_change hX h (a := 0) (by simpa using hr)
    (hc.strength _ le_rfl) (hv n le_rfl) (hw n le_rfl) s
  have hz : field X 0 = 0 := by simp [field]
  have hp : pulse ρ (field_symmetric hX 0) s (train ρ hX c t v n) =
      pulse ρ LinearMap.IsSymmetric.zero s (train ρ hX c t v n) := by
    exact pulse_congr _ _ hz _ _
  rw [hp,zero_sub,norm_neg] at hh
  apply hh.trans
  change r n + _ ≤ r 0 + _
  apply (add_le_add hu le_rfl).trans
  have hh' := mul_le_mul_of_nonneg_left (add_le_add hc.variation (hc.strength n le_rfl))
    (mul_nonneg hk (abs_nonneg s))
  unfold insertionScale
  linarith

end Quench.Protocol
end
