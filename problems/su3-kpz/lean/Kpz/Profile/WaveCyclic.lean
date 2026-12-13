module

public import Kpz.Profile.WaveCountable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Cyclic vectors and the L² representation

A quotient of the spectral measure retains the cyclic representation
if every continuous function agrees almost everywhere with a function
of the quotient coordinates. On the dense orbit this follows by
pulling back L² functions. Equality of norms extends the isometry
to the closed cyclic space.
-/
@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory WeakDual
open scoped ComplexConjugate InnerProductSpace CompactlySupported ENNReal

namespace Kpz.Profile.Cut

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]


variable {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}


section Space

variable (ρ e)

def orbitMap : C(X,ℂ) →ₗ[ℂ] H where
  toFun f := ρ f e
  map_add' f g := by rw [map_add,add_apply]
  map_smul' z f := by rw [map_smul,smul_apply]; rfl

def cyclicSpace : Submodule ℂ H := (orbitMap ρ e).range.topologicalClosure

def orbit : C(X,ℂ) →ₗ[ℂ] cyclicSpace ρ e :=
  (orbitMap ρ e).codRestrict _ (fun f => (orbitMap ρ e).range.le_topologicalClosure ⟨f,rfl⟩)

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem orbit_dense : DenseRange (orbit ρ e) := by
  let w := orbitMap ρ e
  have hi : DenseRange (Set.inclusion (subset_closure (s := Set.range w))) :=
    (denseRange_inclusion_iff _).mpr subset_rfl
  exact hi.comp (Set.rangeFactorization_surjective (f := w)).denseRange
    (continuous_inclusion _)

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma cyclicSpace_closed : IsClosed (cyclicSpace ρ e : Set H) :=
  Submodule.isClosed_topologicalClosure _

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma cyclicSpace_generator : e ∈ cyclicSpace ρ e := by
  apply (orbitMap ρ e).range.le_topologicalClosure
  exact ⟨1,by change ρ 1 e = e; rw [map_one,one_apply_eq_self]⟩

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma cyclicSpace_le {P : Submodule ℂ H} (he : e ∈ P) (hp : IsClosed (P : Set H))
    (hi : ∀ f, InvariantSpace P (ρ f)) : cyclicSpace ρ e ≤ P := by
  refine Submodule.topologicalClosure_minimal _ ?_ hp
  rintro _ ⟨f,rfl⟩
  exact hi f e he

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma cyclicSpace_invariant (f : C(X,ℂ)) : InvariantSpace (cyclicSpace ρ e) (ρ f) := by
  intro v hv
  refine closure_minimal (s := ((orbitMap ρ e).range : Set H)) ?_
    ((cyclicSpace_closed ρ e).preimage (ρ f).continuous) hv
  rintro _ ⟨g,rfl⟩
  apply (orbitMap ρ e).range.le_topologicalClosure
  exact ⟨f*g,by change ρ (f*g) e = ρ f (ρ g e); rw [map_mul,mul_apply_eq_comp]⟩

end Space

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {π : X → Y}

/-- A diagonal realization on any measurable coordinates sufficient
to recover the cyclic orbit. -/
structure CyclicSpectrum (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (ν : Measure Y)
    (π : X → Y) where
  law : MeasurePreserving π (cyclicLaw ρ e) ν
  transform : cyclicSpace ρ e →ₗᵢ[ℂ] Lp ℂ 2 ν
  formula : ∀ f, ∀ᵐ x ∂cyclicLaw ρ e, transform (orbit ρ e f) (π x) = f x

variable [IsProbabilityMeasure (cyclicLaw ρ e)]

theorem cyclicSpectrum_exists (hπ : MeasurePreserving π (cyclicLaw ρ e) ν)
    (hr : ∀ f : C(X,ℂ), ∃ g : Y → ℂ, Measurable g ∧ (g ∘ π) =ᵐ[cyclicLaw ρ e] f) :
    Nonempty (CyclicSpectrum ρ e ν π) := by
  let pull : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (cyclicLaw ρ e) :=
    Lp.compMeasurePreservingₗᵢ ℂ π hπ
  let L := ContinuousMap.toLp (E := ℂ) 2 (cyclicLaw ρ e) ℂ
  have h (f : C(X,ℂ)) : ∃ g, pull g = L f := by
    obtain ⟨g,hg,hgf⟩ := hr f
    have hi : MemLp g 2 ν := by
      rw [← hπ.map_eq,memLp_map_measure_iff hg.aestronglyMeasurable hπ.aemeasurable]
      exact (ContinuousMap.memLp _ ℂ f).ae_eq hgf.symm
    refine ⟨hi.toLp g,Lp.ext ?_⟩
    exact (Lp.coeFn_compMeasurePreserving _ hπ).trans
      ((hπ.quasiMeasurePreserving.ae_eq_comp hi.coeFn_toLp).trans
        (hgf.trans (ContinuousMap.coeFn_toLp _ f).symm))
  choose g hg using h
  let M : C(X,ℂ) →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := g
      map_add' := fun f f' => pull.injective (by rw [map_add,hg,hg,hg,map_add])
      map_smul' := fun z f => pull.injective (by rw [map_smul,hg,hg,map_smul]; rfl) }
  have hn (f : C(X,ℂ)) : ‖M f‖ = ‖orbit ρ e f‖ := by
    have h := congrArg (RCLike.re (K := ℂ)) (cyclicLaw_inner ρ e f f)
    rw [← norm_sq_eq_re_inner,← norm_sq_eq_re_inner] at h
    rw [← pull.norm_map]
    change ‖pull (g f)‖ = ‖ρ f e‖
    rw [hg]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  refine ⟨⟨hπ,M.extendOfIsometry (orbit_dense ρ e) hn,fun f => ?_⟩⟩
  rw [LinearMap.extendOfIsometry_eq]
  have hf := Lp.coeFn_compMeasurePreserving (g f) hπ
  change (fun x => pull (g f) x) =ᵐ[cyclicLaw ρ e] _ at hf
  rw [hg] at hf
  exact hf.symm.trans (ContinuousMap.coeFn_toLp _ f)

end Kpz.Profile.Cut
