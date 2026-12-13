module

public import Kpz.Profile.WaveCyclic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Completeness of the spectral coordinates

Pulling the spectral transform back to the compact spectrum gives an
isometry whose range contains the continuous functions. These are
dense for the Riesz measure, so the original spectral transform is
onto the whole space of square-integrable functions.
-/
@[expose] public section
noncomputable section

open Filter Topology Set MeasureTheory WeakDual
open scoped ComplexConjugate InnerProductSpace CompactlySupported ENNReal

namespace Kpz.Profile.Cut

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

variable {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {π : X → Y}

theorem CyclicSpectrum.surjective (D : CyclicSpectrum ρ e ν π)
    [IsProbabilityMeasure (cyclicLaw ρ e)] : Function.Surjective D.transform := by
  let : (cyclicLaw ρ e).WeaklyRegular := by unfold cyclicLaw; infer_instance
  let : CompleteSpace (cyclicSpace ρ e) := (cyclicSpace_closed ρ e).completeSpace_coe
  let pull : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (cyclicLaw ρ e) :=
    Lp.compMeasurePreservingₗᵢ ℂ π D.law
  let T := pull.comp D.transform
  have h : Set.range (ContinuousMap.toLp (E := ℂ) 2 (cyclicLaw ρ e) ℂ) ⊆ Set.range T := by
    rintro _ ⟨f,rfl⟩
    refine ⟨orbit ρ e f,Lp.ext ?_⟩
    exact (Lp.coeFn_compMeasurePreserving _ D.law).trans
      (Filter.EventuallyEq.trans (D.formula f) (ContinuousMap.coeFn_toLp _ f).symm)
  have hi : IsClosed (Set.range T) := T.isometry.isClosedEmbedding.isClosed_range
  intro y
  have hx := ContinuousMap.toLp_denseRange ℂ (cyclicLaw ρ e) ℂ
    (by norm_num : (2:ℝ≥0∞) ≠ ∞) (pull y)
  obtain ⟨x,hx⟩ := closure_minimal h hi hx
  exact ⟨x,pull.injective hx⟩

end Kpz.Profile.Cut
