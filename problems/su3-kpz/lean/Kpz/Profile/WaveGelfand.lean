module

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.CStarAlgebra.Fuglede
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Continuous functions of a commuting family of unitaries

The norm closure of the generated star algebra is commutative. The
Gelfand transform therefore represents each operator by a continuous
function on one compact space. A closed subspace that reduces the
generators is invariant under this representation.
-/
@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory WeakDual
open scoped ComplexConjugate InnerProductSpace CompactlySupported ENNReal

namespace Kpz.Profile.Cut

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X]


open scoped IsMulCommutative

variable {P : Submodule ℂ H} {s : Set (H →L[ℂ] H)}

def InvariantSpace (P : Submodule ℂ H) (T : H →L[ℂ] H) : Prop :=
  ∀ v, v ∈ P → T v ∈ P

private lemma adjoin_invariant
    (h : ∀ T ∈ s, InvariantSpace P T ∧ InvariantSpace P (star T)) :
    ∀ T ∈ StarAlgebra.adjoin ℂ s, InvariantSpace P T ∧ InvariantSpace P (star T) := by
  intro T hT
  induction hT using StarAlgebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one,star_smul,star_one]
    exact ⟨fun _ hv => P.smul_mem _ hv,fun _ hv => P.smul_mem _ hv⟩
  | add x y _ _ hx hy =>
    rw [star_add]
    exact ⟨fun v hv => P.add_mem (hx.1 v hv) (hy.1 v hv),
      fun v hv => P.add_mem (hx.2 v hv) (hy.2 v hv)⟩
  | mul x y _ _ hx hy =>
    rw [star_mul]
    exact ⟨fun v hv => hx.1 _ (hy.1 v hv),fun v hv => hy.2 _ (hx.2 v hv)⟩
  | star x _ hx =>
    rw [star_star]
    exact hx.symm

theorem exists_continuous_model (hs : ∀ T ∈ s, T ∈ unitary (H →L[ℂ] H))
    (hc : ∀ T ∈ s, ∀ S ∈ s, Commute T S) (hp : IsClosed (P : Set H))
    (hi : ∀ T ∈ s, InvariantSpace P T ∧ InvariantSpace P (star T)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (ρ : C(Y, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)), Function.Injective ρ ∧ s ⊆ Set.range ρ ∧
        ∀ f, InvariantSpace P (ρ f) := by
  have hn (T) (hT : T ∈ s) : IsStarNormal T := ⟨(hs T hT).1.trans (hs T hT).2.symm⟩
  let : IsMulCommutative (StarAlgebra.adjoin ℂ s) :=
    CStarAlgebra.isMulCommutative_adjoin hn (fun a ha b hb _ => hc a ha b hb)
  let A := (StarAlgebra.adjoin ℂ s).topologicalClosure
  let : IsClosed (A : Set (H →L[ℂ] H)) := StarSubalgebra.isClosed_topologicalClosure _
  let g := gelfandStarTransform A
  let ρ := A.subtype.comp g.symm.toStarAlgHom
  refine ⟨characterSpace ℂ A,inferInstance,inferInstance,inferInstance,ρ,
    fun f g' e => g.symm.injective (Subtype.ext e),?_,?_⟩
  · intro T hT
    let a : A := ⟨T,StarSubalgebra.le_topologicalClosure _
      (StarAlgebra.subset_adjoin ℂ s hT)⟩
    refine ⟨g a,?_⟩
    change (g.symm (g a)).val = _
    rw [g.symm_apply_apply]
  intro f v hv
  have hclosed : IsClosed {T : H →L[ℂ] H | T v ∈ P} :=
    hp.preimage (by fun_prop : Continuous fun T : H →L[ℂ] H => T v)
  exact closure_minimal
    (fun T hT => (adjoin_invariant hi T hT).1 v hv) hclosed (g.symm f).property

theorem unitary_value (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (hi : Function.Injective ρ)
    {f : C(X,ℂ)} (hu : ρ f ∈ unitary (H →L[ℂ] H)) (x : X) : ‖f x‖ = 1 := by
  have h : f * star f = 1 := hi (by rw [map_mul,map_star,map_one,hu.2])
  have e := congrArg (fun g : C(X,ℂ) => (g x).re) h
  change (f x * conj (f x)).re = (1:ℂ).re at e
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,Complex.one_re] at e
  nlinarith [norm_nonneg (f x)]

end Kpz.Profile.Cut
