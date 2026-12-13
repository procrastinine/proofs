module

public import Squeezing.HomogeneousContinuity
public import Squeezing.HomogeneousSpectrum
public import Squeezing.GraphCostBridge
public import Squeezing.MixedGaussian

@[expose] public section

/-!
# Transferring an optimal readout through a spectral recurrence

The global phase disappears from the density operator. Arbitrarily
late approximations in operator norm therefore reproduce both the
mean spin and the minimum over the actual transverse axes, even when
the Hamiltonian has no spin-reflection symmetry.
-/

noncomputable section
namespace Squeezing.Homogeneous

open ChainOperators Conjecture Mixed MixedNoise GraphCost Filter Direction
open scoped Topology

variable {N : ℕ} {ρ H U : Op N} {χ ε : ℝ}

def outputState (U : Op N) := evolve U (Mixed.projector (plusX N))

theorem output_continuous (N : ℕ) : Continuous (outputState (N:=N)) :=
  (continuous_id.mul continuous_const).mul ContinuousLinearMap.adjoint.continuous

theorem output_phase (w : ℝ) (U : Op N) : outputState (phase w • U) = outputState U := by
  rw [outputState,outputState,evolve_projector,evolve_projector,smul_apply,
    phase_projector _ _ (phase_norm w)]

theorem output_twist (N : ℕ) (χ : ℝ) : outputState (twist N χ) = state N 1 χ := by
  rw [outputState,initial,twist_product]

theorem output_propagator (H : Op N) (t : ℝ) : outputState (propagator H t) = quench H t := by
  rw [outputState,evolve_projector,quench]

theorem output_near {V : Op N} {w : ℝ} (h : ‖U - phase w • V‖ < ε) :
    dist (phase (-w) • U) V < ε := by
  rw [dist_eq_norm,show phase (-w) • U - V = phase (-w) • (U - phase w • V) by
    rw [smul_sub,smul_smul,←phase_add,neg_add_cancel,phase_zero,one_smul],
    norm_smul,phase_norm,one_mul]
  exact h

theorem positive_of_signal (h : magnetization ρ ≠ 0) : 0 < square (signal ρ) := by
  have hm : mean ρ (jx N) ≠ 0 := right_ne_zero_of_mul h
  rw [square_eq]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hm)
    (sq_nonneg _)) (sq_nonneg _)

theorem magnetization_continuous (N : ℕ) : Continuous (magnetization (N:=N)) :=
  continuous_const.mul (readout (jx N)).continuous

theorem Twists.output (h : Twists H) (χ L : ℝ) {P : Op N → Prop}
    (hp : ∀ᶠ ρ in 𝓝 (state N 1 χ), P ρ) : ∃ t, L < t ∧ P (quench H t) := by
  have ht := (output_continuous N).tendsto (twist N χ)
  rw [output_twist] at ht
  obtain ⟨δ,hδ,hu⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hp)
  obtain ⟨t,w,hl,hd⟩ := h χ L δ hδ
  have hh := hu (output_near hd)
  rw [output_phase,output_propagator] at hh
  exact ⟨t,hl,hh⟩

theorem Twists.optimal (h : Twists H) (hm : magnetization (state N 1 χ) ≠ 0)
    (L : ℝ) (hε : 0 < ε) :
    ∃ t, L < t ∧ |cost (quench H t)-cost (state N 1 χ)| < ε ∧
      |magnetization (quench H t)-magnetization (state N 1 χ)| < ε ∧
      squeezeWitness (Protection.schrodinger H t (plusX N)) (cost (quench H t)) := by
  have hp := positive_of_signal hm
  have hc := Metric.tendsto_nhds.mp (cost_continuous hp).tendsto ε hε
  have hx := Metric.tendsto_nhds.mp ((magnetization_continuous N).tendsto (state N 1 χ)) ε hε
  obtain ⟨t,ht,hq,hb,hp'⟩ := h.output χ L (hc.and (hx.and (signal_pos hp)))
  rw [Real.dist_eq] at hq hb
  exact ⟨t,ht,hq,hb,(witness H t _).mp (attained hp')⟩

theorem sharp {t q : ℝ} (hw : squeezeWitness (Protection.schrodinger H t (plusX N)) q) :
    cost (quench H t) ≤ q := cost_le ((witness H t _).mpr hw)

end Squeezing.Homogeneous
