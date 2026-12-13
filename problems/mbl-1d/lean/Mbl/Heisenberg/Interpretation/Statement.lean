module

public import Mbl.Heisenberg.Statement
public import Mbl.Heisenberg.Interpretation.Limits

/-!
# Identifying the measurements in the Mathlib statement
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Matrix MeasureTheory Filter Mbl.Memory
open scoped Topology Matrix.Norms.L2Operator

namespace Experiment

instance : IsProbabilityMeasure law := inferInstanceAs (IsProbabilityMeasure disorder)

/-- Each coordinate has Lebesgue density 1/2 on the indicated interval. -/
theorem marginal (i : ℤ) :
    law.map (fun ω => ω i) =
      ENNReal.ofReal (1/2) • (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
  Measure.infinitePi_map_eval (fun _ : ℤ => singleField) i

theorem independent :
    ProbabilityTheory.iIndepFun (fun i : ℤ => fun ω : Fields => ω i) law :=
  ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℤ => singleField)
    (X := fun _ x => x) (fun _ => measurable_id)

variable (Λ : Finset ℤ) (W : ℝ) (ω : Fields) (x : ℤ) (t β : ℝ)

lemma pauli_eq : pauli Λ x = Z Λ x := by
  unfold pauli Z
  split
  · unfold Ising.siteZ realDiag
    congr 1
    funext s
    simp only [Ising.spin]
    split <;> simp
  rfl

lemma hamiltonian_eq : hamiltonian Λ W ω = H Λ W ω := by
  unfold hamiltonian H
  simp_rw [pauli_eq]
  rfl

lemma correlation_eq : correlation Λ W ω x t = (finiteCorr Λ W ω 0 x t:ℂ) := by
  rw [correlation,pauli_eq,pauli_eq,hamiltonian_eq,finiteCorr_trace]
  rfl

lemma probability_eq : probability Λ W ω x t = (wallLaw Λ W ω x t).real := by
  funext A
  rw [probability,hamiltonian_eq,wallLaw_born]
  rfl

lemma partition : trace (NormedSpace.exp ((-β) • hamiltonian Λ W ω)) ≠ 0 := by
  rw [hamiltonian_eq]
  exact Thermal.partition_ne (H_selfAdjoint _ _ _) _

lemma mean_real :
    let m := gibbs (hamiltonian Λ W ω) β (pauli Λ 0)
    (m.re : ℂ) = m := by
  rw [hamiltonian_eq,pauli_eq]
  exact Thermal.gibbs_real (H_selfAdjoint _ _ _) _ (Z_selfAdjoint _ _)

lemma connected_eq : connected Λ W ω β = Thermal.finite Λ W ω β := by
  funext s
  rw [connected,hamiltonian_eq,pauli_eq]
  rfl

end Experiment

variable {W ζ : ℝ}

theorem SpreadingBound.experiment (h : SpreadingBound W ζ) : Experiment.Spreading W ζ := by
  obtain ⟨D,hD,hh⟩ := h
  refine ⟨D,hD,fun t => ⟨fun r => spinProfile W r t,?_,spinProfile_sum W t,(hh t).1.abs,
    (hh t).2⟩⟩
  intro r
  refine ⟨fun ω => lineCorr W ω 0 r t,integrable_lineCorr _ _ _ _,fun ω => ?_,rfl⟩
  simp_rw [Experiment.correlation_eq]
  exact (Complex.continuous_ofReal.tendsto _).comp (finiteCorr_tendsto W ω 0 r t)

theorem WallControl.experiment (h : WallControl W ζ) : Experiment.Wall W ζ := by
  intro x
  obtain ⟨K,⟨hm,hp,hK⟩,hh⟩ := h.probabilities x
  refine ⟨K,hm,hp,hK,?_⟩
  apply hh.mono
  intro ω hω t
  refine ⟨lineWallLaw W ω x t,inferInstance,?_,fun u hu => ?_⟩
  · simp_rw [Experiment.probability_eq]
    exact lineWallLaw_limit _ _ _ _
  · have hle : Real.exp (-u) ≤ 2 * Real.exp (-u) := by linarith [Real.exp_pos (-u)]
    obtain ⟨hf,hl⟩ := hω t u hu
    refine ⟨fun l r hl' hr => ?_,hl.trans hle⟩
    rw [Experiment.probability_eq]
    exact (hf _ _ hl' hr).trans hle

theorem MemoryBound.experiment (h : ∀ β : ℝ, MemoryBound W β ζ) : Experiment.Memory W ζ := by
  intro β
  change ∀ᵐ ω ∂disorder, _
  filter_upwards [fields_bounded,h β] with ω hω hm
  refine ⟨thermalCorr W ω β,thermalCorr_continuous W β zero_le_one hω,?_,hm⟩
  simp_rw [Experiment.connected_eq]
  exact thermalCorr_uniform W β zero_le_one hω

end Mbl.Heisenberg
