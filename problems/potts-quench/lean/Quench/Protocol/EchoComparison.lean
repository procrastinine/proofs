module

public import Quench.Protocol.Schedule

/-!
# Comparing two prepared echoes

The complete pulse train followed by inverse free evolution is
a single unitary. This lets us change the preparation separately
after varying the drive and its signed time schedule.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ σ τ : Density H} {v : Columns J H}
    {κ : Type*} [Fintype κ] {X : κ → H →ₗ[ℂ] H} {K : κ → ℝ}
    (hX : ∀ j, (X j).IsSymmetric) (c : ℕ → κ → ℝ) (t : ℕ → ℝ)

def trainUnitary (ρ : Density H) (hX : ∀ j, (X j).IsSymmetric)
    (c : ℕ → κ → ℝ) (t : ℕ → ℝ) : ℕ → H ≃ₗᵢ[ℂ] H
  | 0 => LinearIsometryEquiv.refl ℂ H
  | n+1 => (trainUnitary ρ hX c t n).trans <|
      evolve (ρ.generator_symmetric _ (field_symmetric hX (c (n+1)))) (t (n+1))

def echoUnitary (ρ : Density H) (hX : ∀ j, (X j).IsSymmetric)
    (c : ℕ → κ → ℝ) (t : ℕ → ℝ) (n : ℕ) :=
  (trainUnitary ρ hX c t n).trans
    (evolve (ρ.generator_symmetric 0 LinearMap.IsSymmetric.zero) (elapsed t n)).symm

theorem train_eq_move (n : ℕ) :
    train ρ hX c t v n = move J (trainUnitary ρ hX c t n) v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [train,trainUnitary,ih,move_trans]; rfl

omit [Fintype J] in
theorem trainEcho_eq (ρ σ : Density H) (n : ℕ) :
    trainEcho ρ hX c t σ.purify n = σ.echo (echoUnitary ρ hX c t n) := by
  rw [trainEcho,train_eq_move,pulse,← State.purify_echo,
    LinearIsometryEquiv.inner_map_eq_flip,echoUnitary,move_trans]
  rfl

variable {c} {d : ℕ → κ → ℝ} {n : ℕ} {b R V P p q : ℝ} {a e : κ → ℝ}

def echoError (K : κ → ℝ) (b P R V : ℝ) (a e : κ → ℝ)
    (c d : ℕ → κ → ℝ) (t u : ℕ → ℝ) (n : ℕ) :=
  switchScale K b R (drivenCap K b P R V) / 2 * scheduleCost c d t u n +
    Real.sqrt (preparationScale K b P * ‖a-e‖)

omit [Fintype J] in
theorem prepared_comparison (u : ℕ → ℝ) (h : SourceBound ρ X K b)
    (hc : SwitchBound c n R V) (hd : SwitchBound d n R V) (ha : ‖a‖ ≤ P) (he : ‖e‖ ≤ P)
    (g : GibbsShift ρ σ (field X a) (-1) p) (f : GibbsShift ρ τ (field X e) (-1) q) :
    ‖σ.echo (echoUnitary ρ hX c t n) - τ.echo (echoUnitary ρ hX d u n)‖ ≤
      echoError K b P R V a e c d t u n := by
  have hv : BoundedState ρ (initialCap K b P) σ.purify :=
    ⟨σ.purify_norm,(purify_relative ρ σ).trans_le (h.initial g ha)⟩
  have ht := trainEcho_comparison hX t u h hc hd hv
  rw [trainEcho_eq,trainEcho_eq] at ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (σ.echo (echoUnitary ρ hX d u n)) _).trans
    (add_le_add ht (preparation_change h ha he g f _))

end Quench.Protocol
end
