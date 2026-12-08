import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.Existence.StoneReconstruction
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# The spectral theorem for strongly continuous one-parameter unitary groups

Stone's theorem together with the spectral theorem in projection-valued-measure form
(Reed–Simon I, Theorems VIII.8 and VIII.6), for an arbitrary complex Hilbert space `H`:

* `Kpz.Inputs.UGroup V`: `V : ℝ → H →L[ℂ] H` is a strongly continuous one-parameter unitary group;
* `Kpz.Inputs.SpecRes V P`: `P : Set ℝ → H →L[ℂ] H` is a spectral resolution of `V`: for Borel
  sets, `P B` is self-adjoint, `P ℝ = 1`, `P (A ∩ B) = P A P B`, and for every vector `v` there
  is a finite Borel measure `μ` with `μ B = ‖P B v‖²` and `∫ e^{itω} dμ(ω) = ⟨v, V t v⟩`;
* `spectral`: every `UGroup` has a `SpecRes`. The proof uses Physlib's Stone reconstruction,
  identifies the diagonal scalar measure and checks its Fourier convention.
-/

open MeasureTheory
open scoped InnerProductSpace ENNReal
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics

namespace Kpz.Inputs

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A strongly continuous one-parameter unitary group on `H`. -/
structure UGroup (V : ℝ → H →L[ℂ] H) : Prop where
  zero : V 0 = 1
  add : ∀ s t : ℝ, V (s + t) = V s * V t
  adj : ∀ t : ℝ, ContinuousLinearMap.adjoint (V t) = V (-t)
  cont : ∀ v : H, Continuous fun t : ℝ => V t v

/-- A spectral resolution of the unitary group `V`: a projection-valued family `P` on the
Borel sets of `ℝ` such that, for every vector `v`, `B ↦ ‖P B v‖²` is a finite Borel measure
whose Fourier transform is `t ↦ ⟨v, V t v⟩`. -/
structure SpecRes (V : ℝ → H →L[ℂ] H) (P : Set ℝ → H →L[ℂ] H) : Prop where
  adj : ∀ B, MeasurableSet B → ContinuousLinearMap.adjoint (P B) = P B
  univ : P Set.univ = 1
  inter : ∀ A B, MeasurableSet A → MeasurableSet B → P (A ∩ B) = P A * P B
  meas : ∀ v : H, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    (∀ B, MeasurableSet B → μ B = ENNReal.ofReal (‖P B v‖ ^ 2)) ∧
    ∀ t : ℝ, charFun μ t = ⟪v, V t v⟫_ℂ

end Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem scalarMeasure_self (P : WOTSpectralMeasure ℝ H) (v : H) :
    P.scalarMeasure v v = (P.diagonalMeasure v).withDensityᵥ (fun _ => (1 : ℂ)) := by
  apply VectorMeasure.ext
  intro B hB
  rw [P.scalarMeasure_apply, P.inner_eq_inner_projection, inner_self_eq_norm_sq_to_K,
    withDensityᵥ_apply (integrable_const _) hB, setIntegral_const]
  simp [Measure.real, P.diagonalMeasure_apply_eq_norm_sq v B hB]

private theorem charFun_group (P : WOTSpectralMeasure ℝ H) (v : H) (t : ℝ) :
    charFun (P.diagonalMeasure v) t = ⟪v, P.expIntegral t v⟫_ℂ := by
  rw [WOTSpectralMeasure.expIntegral, P.boundedIntegral_inner _ _ _ _
    (P.scalarMeasure_isFiniteVariation v v), scalarMeasure_self]
  change charFun (P.diagonalMeasure v) t =
    VectorMeasure.integral _ (WOTSpectralMeasure.expFunction t) (ContinuousLinearMap.mul ℝ ℂ)
  rw [VectorMeasure.integral_mul_withDensityᵥ_one, charFun_apply_real]
  simp [WOTSpectralMeasure.expFunction]

end Kpz.Inputs

namespace Kpz.Inputs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The spectral theorem for strongly continuous one-parameter unitary groups**: every such
group on a complex Hilbert space has a spectral resolution. -/
theorem spectral (V : ℝ → H →L[ℂ] H) (hV : UGroup V) : ∃ P : Set ℝ → H →L[ℂ] H, SpecRes V P := by
  have unit : ∀ t, V t ∈ unitary (H →L[ℂ] H) := by
    intro t
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hV.adj,
      ← hV.add, ← hV.add, neg_add_cancel, add_neg_cancel, hV.zero]
    exact ⟨rfl, rfl⟩
  let P := stoneReconstructionSpectralMeasure hV.zero hV.add unit hV.cont
  refine ⟨fun B => ContinuousLinearMapWOT.toCLM (P B), ?_⟩
  constructor
  · intro B _
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact congrArg ContinuousLinearMapWOT.toCLM (P.isStarProjection B).isSelfAdjoint
  · exact congrArg ContinuousLinearMapWOT.toCLM P.univ
  · intro A B hA hB
    exact congrArg ContinuousLinearMapWOT.toCLM (P.comp_eq_of_inter hA hB).symm
  · intro v
    refine ⟨P.diagonalMeasure v, inferInstance, P.diagonalMeasure_apply_eq_norm_sq v, ?_⟩
    intro t
    rw [stoneCandidateGenerator_reconstruction hV.zero hV.add unit hV.cont v t]
    exact charFun_group P v t

end Kpz.Inputs
