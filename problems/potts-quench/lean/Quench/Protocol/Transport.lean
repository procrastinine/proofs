module

public import Quench.Protocol.Fields

/-!
# Uniform entropy along a sequence of real pulses

A switched trajectory is a sequence of unitaries. On each interval
the only requirement is commutation with its generator. Neither
dimensions, step count, duration signs nor durations enter the
bound. In particular it also applies at an intermediate time when
the last interval is shortened.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open Finset

variable {J H κ : Type*} [Fintype J] [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : State J H} {X : κ → H →ₗ[ℂ] H} {K : κ → ℝ} {b R V B : ℝ}
    {c : ℕ → κ → ℝ} {n : ℕ} {ω : ℕ → State J H}

structure SwitchBound (c : ℕ → κ → ℝ) (n : ℕ) (R V : ℝ) : Prop where
  strength : ∀ i ≤ n, ‖c i‖ ≤ R
  variation : ∑ i ∈ range n, ‖c (i+1) - c i‖ ≤ V

def transportCap (K : κ → ℝ) (b B R V : ℝ) :=
  entropyCap b B ((∑ j, K j)*(V+2*R))

theorem SourceBound.transport (h : SourceBound ρ X K b) (hc : SwitchBound c n R V)
    (h₀ : (ω 0).relative ρ ≤ B)
    (he : ∀ i < n, (ω (i+1)).relative ρ + (ω (i+1)).expect (field X (c (i+1))) =
      (ω i).relative ρ + (ω i).expect (field X (c (i+1)))) :
    ∀ i ≤ n, (ω i).relative ρ ≤ transportCap K b B R V := by
  have hk := h.total_nonnegative
  have hr := (norm_nonneg _).trans (hc.strength 0 (Nat.zero_le _))
  have hd (i : ℕ) : 0 ≤ (ω i).relative ρ := (h.faithful.supported _).relative_nonneg
  apply entropy_at_switches (Y := fun i j => (ω j).expect (field X (c i)))
    (V := fun i => (∑ j, K j)*‖c (i+1)-c i‖) (R := (∑ j, K j)*R)
    h.exponent (h.threshold.trans (by norm_num)) (fun i _ => hd i) h₀ he (by positivity)
  · intro i hi
    exact (h.linear (ω i) (c i)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc.strength i hi) hk)
      (Real.rpow_nonneg (add_nonneg zero_le_one (hd i)) _))
  · exact fun i _ => mul_nonneg hk (norm_nonneg _)
  · exact fun i _ => (le_abs_self _).trans (h.difference (ω i) (c (i+1)) (c i))
  rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hc.variation hk]

def UnitaryStep (ρ σ τ : State J H) (T : H →ₗ[ℂ] H) :=
  ∃ U : H ≃ₗᵢ[ℂ] H, τ = σ.evolve U ∧ Function.Commute (ρ.generator T) U

theorem UnitaryStep.balance {σ τ : State J H} {T : H →ₗ[ℂ] H}
    (h : UnitaryStep ρ σ τ T) :
    τ.relative ρ + τ.expect T = σ.relative ρ + σ.expect T := by
  obtain ⟨U,rfl,hU⟩ := h
  exact ρ.conservation σ T U hU

theorem SourceBound.switches (h : SourceBound ρ X K b) (hc : SwitchBound c n R V)
    (h₀ : (ω 0).relative ρ ≤ B)
    (hu : ∀ i < n, UnitaryStep ρ (ω i) (ω (i+1)) (field X (c (i+1)))) :
    ∀ i ≤ n, (ω i).relative ρ ≤ transportCap K b B R V :=
  h.transport hc h₀ (fun i hi => (hu i hi).balance)

def drivenCap (K : κ → ℝ) (b P R V : ℝ) :=
  transportCap K b (entropyCap b ((∑ j, K j)*P) ((∑ j, K j)*P)) R V

theorem SourceBound.driven (h : SourceBound ρ X K b) (hc : SwitchBound c n R V)
    {p P : ℝ} {d : κ → ℝ} (hd : ‖d‖ ≤ P)
    (hg : GibbsShift ρ (ω 0) (field X d) (-1) p)
    (hu : ∀ i < n, UnitaryStep ρ (ω i) (ω (i+1)) (field X (c (i+1)))) :
    ∀ i ≤ n, (ω i).relative ρ ≤ drivenCap K b P R V :=
  h.switches hc (h.initial hg hd) hu

end Quench.Protocol
end
