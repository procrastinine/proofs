module

public import Mbl.Jacobi.Sectors
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# A Borel version of the two spectral tests

A small difference of field expectations is a closed condition on
normalized eigenvector data. Away from degeneracies this is equivalent
to the derivative test on ordered levels. The equivalence lets us
integrate the estimates over measurable families of interaction matrices
without choosing measurable diagonalizers.
-/

@[expose] public section
noncomputable section

open Matrix Function Filter
open scoped Topology

namespace Mbl.Jacobi

open Probability Memory

variable {I J : Type*} [Fintype J]

/-- Either a small gap or a pair indistinguishable, up to r, by every
one of the specified field observables. -/
def Observation (H : Matrix J J ℂ) (B : I → Matrix J J ℂ) (w r : ℝ) : Prop :=
  SmallGap H w ∨ ∃ p q : State H, star p.vec ⬝ᵥ q.vec = 0 ∧
    ∀ i, |(elem p.vec (B i) p.vec).re - (elem q.vec (B i) q.vec).re| ≤ r

section Measurability

variable [Fintype I]

private lemma measurableSet_data (w r : ℝ) :
    MeasurableSet {a : Matrix J J ℂ × (I → Matrix J J ℂ) | Observation a.1 a.2 w r} := by
  let : SigmaCompactSpace (Matrix J J ℂ) := inferInstanceAs (SigmaCompactSpace (J → J → ℂ))
  let : SecondCountableTopology (Matrix J J ℂ) :=
    inferInstanceAs (SecondCountableTopology (J → J → ℂ))
  let A := Matrix J J ℂ × (I → Matrix J J ℂ)
  let E := ℝ × (J → ℂ)
  let W := A × E × E
  let H : W → Matrix J J ℂ := fun z => z.1.1
  let B : W → I → Matrix J J ℂ := fun z => z.1.2
  let a : W → ℝ := fun z => z.2.1.1
  let p : W → J → ℂ := fun z => z.2.1.2
  let b : W → ℝ := fun z => z.2.2.1
  let q : W → J → ℂ := fun z => z.2.2.2
  have hH : Continuous H := continuous_fst.fst
  have hB (i : I) : Continuous (fun z => B z i) :=
    (continuous_apply i).comp (continuous_fst.snd : Continuous B)
  have ha : Continuous a := continuous_snd.fst.fst
  have hp : Continuous p := continuous_snd.fst.snd
  have hb : Continuous b := continuous_snd.snd.fst
  have hq : Continuous q := continuous_snd.snd.snd
  let C : Set W := {z |
    star (p z) ⬝ᵥ p z = 1 ∧ H z *ᵥ p z = (a z : ℂ) • p z ∧
    star (q z) ⬝ᵥ q z = 1 ∧ H z *ᵥ q z = (b z : ℂ) • q z ∧
    star (p z) ⬝ᵥ q z = 0 ∧
    ∀ i, |(elem (p z) (B z i) (p z)).re - (elem (q z) (B z i) (q z)).re| ≤ r}
  have hC : IsClosed C := by
    dsimp only [C,elem]
    refine IsClosed.and (isClosed_eq ?_ continuous_const)
      (IsClosed.and (isClosed_eq ?_ ?_) (IsClosed.and (isClosed_eq ?_ continuous_const)
      (IsClosed.and (isClosed_eq ?_ ?_) (IsClosed.and (isClosed_eq ?_ continuous_const) ?_))))
    all_goals try fun_prop
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    have hi := hB i
    fun_prop
  have he : {z : A | Observation z.1 z.2 w r} =
      {z : A | SmallGap z.1 w} ∪ Prod.fst '' C := by
    ext z
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨u,v,ho,hd⟩
      exact ⟨(z,(u.energy,u.vec),(v.energy,v.vec)),
        ⟨u.unit,u.eigen,v.unit,v.eigen,ho,hd⟩,rfl⟩
    · rintro ⟨⟨z',⟨e,u⟩,⟨f,v⟩⟩,⟨hu,heu,hv,hev,ho,hd⟩,rfl⟩
      exact ⟨⟨e,u,hu,heu⟩,⟨f,v,hv,hev⟩,ho,hd⟩
  obtain ⟨U,hU,hU'⟩ := IsSigmaCompact.image continuous_fst
    (isSigmaCompact_univ.of_isClosed_subset hC (Set.subset_univ C))
  rw [he,← hU']
  exact (measurableSet_smallGap continuous_fst w).union
    (MeasurableSet.iUnion fun k => (hU k).measurableSet)

theorem measurableSet_observation {X : Type*} [MeasurableSpace X]
    {H : X → Matrix J J ℂ} {B : X → I → Matrix J J ℂ}
    (hH : Measurable H) (hB : Measurable B) (w r : ℝ) :
    MeasurableSet {x | Observation (H x) (B x) w r} :=
  (measurableSet_data w r).preimage (hH.prodMk hB)

end Measurability

variable [DecidableEq I] [DecidableEq J] (S : SpectralBlock I J) {x : I → ℝ}

lemma regular_labels (hs : Injective (S.levels x)) : RegularLevels S.levels x := by
  intro a i
  obtain ⟨p,hp⟩ := (S.spectrum x).state a
  exact (S.derivative hs i p hp).differentiableAt

theorem ordered_derivative (hs : Injective (S.levels x))
    (a : J) (p : State (S.H x)) (hp : p.energy = (S.hermitian x).eigenvalues a) (i : I) :
    HasDerivAt (fun t => (S.hermitian (update x i t)).eigenvalues a)
      (elem p.vec (S.B i) p.vec).re (x i) := by
  obtain ⟨σ,hσ,hnear⟩ := local_order S.spectrum (regular_labels S hs) hs
  have he : p.energy = S.levels x (σ a) := hp.trans (congrFun hσ a)
  exact (S.derivative hs i p he).congr_of_eventuallyEq (hnear a i)

/-- For any affine sector with continuous labels, the physical tests
are exactly a Borel predicate of the matrix and its field directions. -/
theorem physical_iff_observation {w r : ℝ} (hw : 0 ≤ w) :
    PhysicalTest S.hermitian w r x ↔ Observation (S.H x) S.B w r := by
  by_cases hg : SmallGap (S.H x) w
  · exact iff_of_true (Or.inl hg) (Or.inl hg)
  let H := S.hermitian x
  have hs : Injective (S.levels x) := by
    obtain ⟨σ,hσ⟩ := (S.spectrum x).permutation
    intro a b he
    have h : H.eigenvalues (σ.symm a) = H.eigenvalues (σ.symm b) := by
      rw [hσ, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, he]
    by_contra hne
    exact hg (smallGap_of_eigenvalues H (σ.symm.injective.ne hne)
      (by rwa [h,sub_self,abs_zero]))
  have hr : RegularLevels (fun y => (S.hermitian y).eigenvalues) x :=
    fun a i => (ordered_derivative S hs a (spectralState H a) rfl i).differentiableAt
  have hd (a b : J) (p q : State (S.H x)) (hp : p.energy = H.eigenvalues a)
      (hq : q.energy = H.eigenvalues b) (i : I) :
      fieldDerivative (fun y => (S.hermitian y).eigenvalues a - (S.hermitian y).eigenvalues b) i x =
        (elem p.vec (S.B i) p.vec).re - (elem q.vec (S.B i) q.vec).re :=
    ((ordered_derivative S hs a p hp i).fun_sub (ordered_derivative S hs b q hq i)).deriv
  constructor
  · intro h
    obtain ⟨a,b,hab,hp⟩ := (h.resolve_left hg).resolve_left (not_not.mpr hr)
    have hf := hp.resolve_left fun hv => hg (smallGap_of_eigenvalues H hab hv)
    refine Or.inr ⟨spectralState H a,spectralState H b,?_,fun i => ?_⟩
    · dsimp only [spectralState]
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
      exact H.eigenvectorBasis.inner_eq_zero hab
    · rw [← hd a b _ _ rfl rfl i]
      exact hf i
  · intro h
    obtain ⟨p,q,ho,hf⟩ := h.resolve_left hg
    have hl : HasLevels (S.H x) H.eigenvalues :=
      ⟨_,H.eigenvectorUnitary.property,coords_spectral H⟩
    obtain ⟨a,b,hab,hp,hq⟩ := hl.orthogonal_labels p q ho
    refine Or.inr (Or.inr ⟨a,b,hab,Or.inr (fun i => ?_)⟩)
    rw [hd a b p q hp hq i]
    exact hf i

omit [DecidableEq I] [DecidableEq J] in
lemma Observation.mono_fields {D : Type*} {H : Matrix J J ℂ} {B : D → Matrix J J ℂ}
    {w r : ℝ} (h : Observation H B w r) (σ : I → D) : Observation H (B ∘ σ) w r := by
  refine h.imp_right ?_
  rintro ⟨p,q,ho,hf⟩
  exact ⟨p,q,ho,fun i => hf (σ i)⟩

section Families

variable [Fintype I] {X : Type*} [MeasurableSpace X] (A : X → SpectralBlock I J)

/-- Joint measurability requires only measurability of the matrices,
even if no measurable choice of the diagonalizers is given. -/
theorem measurableSet_physical
    (hH : Measurable (fun p : X × (I → ℝ) => (A p.1).H p.2)) {w : ℝ} (hw : 0 ≤ w) (r : ℝ) :
    MeasurableSet {p : X × (I → ℝ) | PhysicalTest (A p.1).hermitian w r p.2} := by
  have hb : Measurable (fun p : X × (I → ℝ) => (A p.1).B) := by
    refine Measurable.of_eval fun i => ?_
    let f := fun (v : I → ℝ) (p : X × (I → ℝ)) => (A p.1).H v
    have hf (v : I → ℝ) : Measurable (f v) :=
      hH.comp (measurable_fst.prodMk (measurable_const (a := v)))
    have he : (fun p : X × (I → ℝ) => (A p.1).B i) = f (update 0 i 1) - f 0 := by
      ext p
      simp [f,(A p.1).line]
    rw [he]
    exact Measurable.of_eval_matrix _ fun _ _ =>
      (hf _).eval_matrix.sub (hf _).eval_matrix
  simp_rw [physical_iff_observation _ hw]
  exact measurableSet_observation hH hb _ _

end Families

namespace Sectors

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L : Ω → Type*}
    [∀ τ, Fintype (L τ)] [∀ τ, DecidableEq (L τ)]
    (A : ∀ τ, SpectralBlock I (L τ))

/-- The direct sum is again an affine Hermitian family with continuous
labels, for use in the observation criterion. -/
def direct : SpectralBlock I (Σ τ, L τ) where
  H := operator A
  B i := blockDiagonal' (fun τ => (A τ).B i)
  levels := labels A
  spectrum := spectrum A
  continuous := (continuous_pi (fun τ => (A τ).continuous)).matrix_blockDiagonal'
  continuous_levels a := (A a.1).continuous_levels a.2
  line x i t := by
    rw [operator,operator, ← blockDiagonal'_smul, ← blockDiagonal'_add]
    congr 1
    exact funext fun τ => (A τ).line x i t

end Sectors

end Mbl.Jacobi
