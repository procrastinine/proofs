import Kpz.Profile.WaveUniformRotated

/-!
# The two intermediate bases at either corner

The incoming product at a corner uses one list and the initial
basis. The adjoint product uses the other list and the final
basis. The two orthonormal bases are consequently independent and
uniform, even though the pairs at opposite corners are dependent.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n m : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Plane (Fin n)} {U V : Ω → RotationGroup n}
  {L M : List ι} {R : ℝ} {s : ι → RowLabel}

namespace Draw

variable (h : Draw μ p U V) (A : Side n L) (B : Side n M)

def first (h : Draw μ p U V) (A : Side n L) : Factor μ n :=
  ⟨fun x => A.value (p x),fun i j => (A.continuous.matrix_elem i j).measurable.comp h.array.measurable,
    ae_of_all _ fun _ => A.det _⟩

def second (h : Draw μ p U V) (B : Side n M) : Factor μ n :=
  ⟨fun x => B.product (p x,U x),fun i j => (B.product_entries.entry i j).comp h.seed,
    ae_of_all _ fun _ => B.product_det _⟩

include h in
lemma pair_fresh [IsProbabilityMeasure μ] (hl : (L++M).Nodup) :
    IndepFun (fun x => B.basis (p x,U x)) (fun x => A.adjoint.basis (p x,V x)) μ := by
  have : Nonempty (Plane (Fin n)) := ⟨basePlane n⟩
  exact B.basis_local.independent A.adjoint.basis_local B.basis_measurable
    A.adjoint.basis_measurable (fun {i} hi hj => (List.nodup_append.mp hl).2.2 i hj i hi rfl) h

include h in
lemma frame_map_first :
    μ.map (fun x => B.basis (p x,U x)) = haar n := by
  have hh : MeasurePreserving (fun x => (p x,U x)) μ (Side.law n ι) :=
    ((MeasurePreserving.id _).prod measurePreserving_fst).comp h
  rw [← B.basis_haar,← hh.map_eq,Measure.map_map B.basis_measurable hh.measurable]
  rfl

include h in
lemma frame_map_last :
    μ.map (fun x => A.adjoint.basis (p x,V x)) = haar n := by
  have hh : MeasurePreserving (fun x => (p x,V x)) μ (Side.law n ι) :=
    ((MeasurePreserving.id _).prod measurePreserving_snd).comp h
  rw [← A.adjoint.basis_haar,← hh.map_eq,Measure.map_map A.adjoint.basis_measurable hh.measurable]
  rfl

theorem corner [IsProbabilityMeasure μ] (P : Partition n m) (hl : (L++M).Nodup) :
    ∃ X : Factor μ n, Frame X m ∧ ∀ᵐ x ∂μ,
      P.Normal (QR.orth ((h.second B).value x))
        (QR.orth (((h.first A).value x)ᴴ * (V x).val)) (X.value x) := by
  have hb := B.basis_measurable.comp h.seed
  have ha := A.adjoint.basis_measurable.comp
    (h.array.measurable.prodMk h.measurable.snd.snd)
  obtain ⟨X,hx,he⟩ := P.toGroups.joint μ (fun x => B.basis (p x,U x))
    (fun x => A.adjoint.basis (p x,V x)) hb ha (h.pair_fresh A B hl)
    (h.frame_map_first B) (h.frame_map_last A)
  refine ⟨X,hx,?_⟩
  simpa only [first,second,Side.basis,Side.adjoint,Side.product] using he

theorem tracks [IsProbabilityMeasure μ] (hs : ∀ i, Small R (s i)) (w : ℂ)
    (hl : (L++M).Nodup)
    (hf : ∀ i (r : ℕ), r < n →
      Fine n r (params hs w i).re ∧ Fine n r (-(params hs w i).re)) :
    let G := (h.first (side n hs L w)).value
    let H := (h.second (side n hs M w)).value
    let t := elapsed (params hs w) n L
    Paths μ (fun x => QR.orth (H x)) G t ∧
    Paths μ (fun x => QR.orth (H x)) (fun x => (G x)⁻¹ᴴ) t := by
  let B := side n hs M w
  have hb : Supported M (fun q => (B.basis q).val) :=
    fun _ _ _ he => congrArg Subtype.val (B.basis_local _ _ _ he)
  have hp := h.paths_pair (fun q => (B.basis q).val) B.basis_entries hb
    (ae_of_all _ fun x => unit (B.basis (p x,U x))) hf (h.walk_rail hs w L) hl
  simpa only [B,first,second,Side.basis,side] using hp

end Draw

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
