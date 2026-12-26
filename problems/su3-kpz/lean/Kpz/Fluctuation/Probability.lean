import Kpz.Fluctuation.Normalizer
import Kpz.Profile.WaveCyclicFull

/-!
# A probability space for the limiting colour field

Consider the spectrum of the commutative algebra of observables.
The expectation at the constant vector defines a probability measure
on this compact space. The cyclic representation identifies the
whole fluctuation space with the resulting complex L² space.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

open MeasureTheory WeakDual
open scoped IsMulCommutative ENNReal CompactlySupported

variable {V : Space d ≃ₗᵢ[ℂ] Space d}

def Points (d : ℕ) [NeZero d] := characterSpace ℂ (observables d)

instance (d : ℕ) [NeZero d] : TopologicalSpace (Points d) :=
  inferInstanceAs (TopologicalSpace (characterSpace ℂ (observables d)))
instance (d : ℕ) [NeZero d] : CompactSpace (Points d) :=
  inferInstanceAs (CompactSpace (characterSpace ℂ (observables d)))
instance (d : ℕ) [NeZero d] : T2Space (Points d) :=
  inferInstanceAs (T2Space (characterSpace ℂ (observables d)))

instance (d : ℕ) [NeZero d] : MeasurableSpace (Points d) := borel _
instance (d : ℕ) [NeZero d] : BorelSpace (Points d) := ⟨rfl⟩

def symbol (d : ℕ) [NeZero d] : observables d ≃⋆ₐ[ℂ] C(Points d,ℂ) :=
  gelfandStarTransform (observables d)

def representation (d : ℕ) [NeZero d] : C(Points d,ℂ) →⋆ₐ[ℂ] Operator d :=
  (observables d).subtype.comp (symbol d).symm.toStarAlgHom

lemma representation_symbol (A : observables d) :
    representation d (symbol d A) = A.val := by
  change ((symbol d).symm (symbol d A)).val = _
  rw [StarAlgEquiv.symm_apply_apply]

def fieldLaw (d : ℕ) [NeZero d] : Measure (Points d) :=
  cyclicLaw (representation d) (unitVec d)

instance fieldLaw_probability (d : ℕ) [NeZero d] : IsProbabilityMeasure (fieldLaw d) :=
  cyclicLaw_probability _ _ (norm_vacuum d)

instance fieldLaw_regular (d : ℕ) [NeZero d] : (fieldLaw d).Regular := by
  unfold fieldLaw cyclicLaw
  infer_instance

abbrev Variables (d : ℕ) [NeZero d] := Lp ℂ 2 (fieldLaw d)

def asFunction (x : TestSeq d) := symbol d ⟨multiplier x,test_observable x⟩

lemma orbit_test (x : TestSeq d) :
    orbitMap (representation d) (unitVec d) (asFunction x) = realize d x := by
  change representation d (symbol d _) (unitVec d) = _
  rw [representation_symbol]
  exact multiplier_vacuum x

lemma full_orbit (d : ℕ) [NeZero d] :
    DenseRange (orbitMap (representation d) (unitVec d)) := by
  intro v
  refine closure_mono ?_ (realize_dense d v)
  rintro _ ⟨x,rfl⟩
  exact ⟨_,orbit_test x⟩

lemma full_variables (d : ℕ) [NeZero d] :
    DenseRange (ContinuousMap.toLp (E:=ℂ) 2 (fieldLaw d) ℂ) :=
  ContinuousMap.toLp_denseRange ℂ (fieldLaw d) ℂ (by norm_num : (2:ℝ≥0∞) ≠ ∞)

theorem full_representation {H Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MeasurableSpace Z]
    [BorelSpace Z] (ρ : C(Z,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H)
    [IsProbabilityMeasure (cyclicLaw ρ e)] (hd : DenseRange (orbitMap ρ e)) :
    ∃ J : H ≃ₗᵢ[ℂ] Lp ℂ 2 (cyclicLaw ρ e),
      ∀ f, J (orbitMap ρ e f) = ContinuousMap.toLp 2 (cyclicLaw ρ e) ℂ f := by
  let L := (ContinuousMap.toLp (E:=ℂ) 2 (cyclicLaw ρ e) ℂ).toLinearMap
  have hn (f : C(Z,ℂ)) : ‖L f‖ = ‖orbitMap ρ e f‖ := by
    have h := congrArg (RCLike.re (K := ℂ)) (cyclicLaw_inner ρ e f f)
    rw [← norm_sq_eq_re_inner,← norm_sq_eq_re_inner] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have : (cyclicLaw ρ e).WeaklyRegular := by unfold cyclicLaw; infer_instance
  have hl : DenseRange L := ContinuousMap.toLp_denseRange ℂ (cyclicLaw ρ e) ℂ
    (by norm_num : (2:ℝ≥0∞) ≠ ∞)
  refine ⟨(LinearEquiv.refl ℂ _).extendOfIsometry (orbitMap ρ e) L hd hl hn,fun f => ?_⟩
  exact (LinearEquiv.refl ℂ _).extendOfIsometry_eq (orbitMap ρ e) L hd hl hn f

theorem identify (d : ℕ) [NeZero d] :
    ∃ J : Space d ≃ₗᵢ[ℂ] Variables d, ∀ f, J (orbitMap (representation d) (unitVec d) f) =
      ContinuousMap.toLp 2 (fieldLaw d) ℂ f := by
  have : IsProbabilityMeasure (cyclicLaw (representation d) (unitVec d)) := fieldLaw_probability d
  exact full_representation _ _ (full_orbit d)

def random (d : ℕ) [NeZero d] : Space d ≃ₗᵢ[ℂ] Variables d := (identify d).choose

lemma random_orbit (f : C(Points d,ℂ)) :
    random d (orbitMap (representation d) (unitVec d) f) =
      ContinuousMap.toLp 2 (fieldLaw d) ℂ f := (identify d).choose_spec f

lemma random_test (x : TestSeq d) :
    random d (realize d x) = ContinuousMap.toLp 2 (fieldLaw d) ℂ (asFunction x) := by
  exact (congrArg (random d) (orbit_test x).symm).trans (random_orbit (asFunction x))

lemma random_test_ae (x : TestSeq d) :
    ⇑(random d (realize d x)) =ᵐ[fieldLaw d] asFunction x := by
  rw [random_test]
  exact ContinuousMap.coeFn_toLp _ _

lemma integral_symbol (A : observables d) :
    ∫ ω, symbol d A ω ∂fieldLaw d = ⟪unitVec d,A.val (unitVec d)⟫_ℂ := by
  rw [fieldLaw,integral_cyclicLaw,representation_symbol]

end Kpz.Fluctuation
