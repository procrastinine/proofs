module

public import Quench.Protocol.Stationary

/-!
# Trajectories of purified states

Number controls from zero, with index zero reserved for the
preparing field. At step j we apply the field numbered j for
its signed duration. The entropy bound is simultaneous over every
step, including prefixes and a shortened final pulse.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v w : Columns J H}

theorem ColumnPhases.norm_eq (h : ColumnPhases v w) : ‖w‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨z,hz,he⟩ := h j
  rw [he,norm_smul,hz,one_mul]

theorem ColumnPhases.expect (h : ColumnPhases v w) (T : H →ₗ[ℂ] H) :
    ⟪w,leftAction J T w⟫_ℂ = ⟪v,leftAction J T v⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨z,hz,he⟩ := h j
  rw [leftAction_apply,leftAction_apply,he,map_smul,inner_smul_left,inner_smul_right,
    ← mul_assoc,mul_comm (starRingEnd ℂ z),Complex.mul_conj',hz]
  simp

variable [FiniteDimensional ℂ H] {ρ : Density H} {D : ℝ}

theorem ColumnPhases.bounded (h : ColumnPhases v w) (hv : BoundedState ρ D v) :
    BoundedState ρ D w := by
  have hw := h.norm_eq.trans hv.1
  refine ⟨hw,le_trans (le_of_eq (State.relative_eq_of_diagonal _ ?_)) hv.2⟩
  intro x
  have he : (∑ j, ‖⟪x,w j⟫_ℂ‖^2) = ∑ j, ‖⟪x,v j⟫_ℂ‖^2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨z,hz,he⟩ := h j
    rw [he,inner_smul_right,norm_mul,hz,one_mul]
  simpa only [hv.1,hw,one_pow,one_mul] using
    (columnReduction_diagonal ρ w x).trans (he.trans (columnReduction_diagonal ρ v x).symm)

variable {κ : Type*} [Fintype κ] {X : κ → H →ₗ[ℂ] H}
    (hX : ∀ j, (X j).IsSymmetric) (c : ℕ → κ → ℝ) (t : ℕ → ℝ)

def train (ρ : Density H) (hX : ∀ j, (X j).IsSymmetric)
    (c : ℕ → κ → ℝ) (t : ℕ → ℝ) (v : Columns J H) : ℕ → Columns J H
  | 0 => v
  | n+1 => pulse ρ (field_symmetric hX (c (n+1))) (t (n+1)) (Quench.Protocol.train ρ hX c t v n)

theorem train_norm (n : ℕ) : ‖train ρ hX c t v n‖ = ‖v‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [train,LinearIsometryEquiv.norm_map,ih]

theorem ColumnPhases.train (h : ColumnPhases v w) (n : ℕ) :
    ColumnPhases (Quench.Protocol.train ρ hX c t v n) (Quench.Protocol.train ρ hX c t w n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.pulse _ _ _

variable {K : κ → ℝ} {b R V P : ℝ} {n : ℕ} {c}

theorem SourceBound.train (h : SourceBound ρ X K b) (hc : SwitchBound c n R V)
    (hv : BoundedState ρ D v) :
    ∀ i ≤ n, BoundedState ρ (transportCap K b D R V) (Quench.Protocol.train ρ hX c t v i) := by
  have hn (i) : ‖Quench.Protocol.train ρ hX c t v i‖ = 1 := (train_norm (ρ := ρ) (v := v) hX c t i).trans hv.1
  have ht := h.transport (ω := fun i => leftState ρ (Quench.Protocol.train ρ hX c t v i)) hc
    (B := D) hv.2 (fun i _ => pulse_balance ρ (field_symmetric hX _) (hn i) _)
  exact fun i hi => ⟨hn i,ht i hi⟩

omit [Fintype J] in
theorem SourceBound.prepared_train (h : SourceBound ρ X K b) (hc : SwitchBound c n R V)
    {σ : Density H} {p : ℝ} (hd : ‖c 0‖ ≤ P)
    (hg : GibbsShift ρ σ (Quench.Protocol.field X (c 0)) (-1) p) :
    ∀ i ≤ n, BoundedState ρ (drivenCap K b P R V) (Quench.Protocol.train ρ hX c t σ.purify i) :=
  h.train hX t hc ⟨σ.purify_norm,(purify_relative ρ σ).trans_le (h.initial hg hd)⟩

end Quench.Protocol
end
