import Kpz.Profile.ScatterCharge

/-!
# Joint continuity of refactorization

For separated rapidities the output of a given permutation is unique.
The defining polynomial identities have a closed graph even when all
widths, rapidities and input planes vary at once. Compactness of the
plane register then gives continuity in all these parameters.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  {Y : Type*} [TopologicalSpace Y] {s : Y → α → RowLabel}
  (hv : ∀ i, Continuous (fun y => (s y i).v)) (hr : ∀ i, Continuous (fun y => (s y i).r))

include hr

lemma varying_charge (q : Matrix d d ℂ) (L : List α) {P : Y → α → Plane d} (hp : Continuous P) :
    Continuous fun y => charge (s y) q L (P y) := by
  induction L with
  | nil => exact continuous_const
  | cons i L ih =>
    exact ((hr i).mul (Complex.continuous_re.comp (continuous_const.matrix_mul
      ((coord_continuous i).comp hp)).matrix_trace)).add ih

include hv

lemma varying_product (L : List α) {P : Y → α → Plane d} (hp : Continuous P) (z : ℂ) :
    Continuous fun y => product (s y) L (P y) z := by
  induction L with
  | nil => exact continuous_const
  | cons i L ih =>
    have hi : Continuous fun y => (P y i).val :=
      ((continuous_apply i).comp hp).subtype_val
    have h : Continuous fun y => (s y i).factor (P y i).val z := by
      unfold RowLabel.factor RowLabel.upper RowLabel.lower
      fun_prop
    exact h.matrix_mul ih

lemma varying_reorders {L M : List α} (hs : ∀ y, Separated (s y) L)
    {T : Y → (α → Plane d) → α → Plane d} (ht : ∀ y, Reorders (s y) L M (T y)) :
    Continuous (Function.uncurry T) := by
  let D := (Y × (α → Plane d)) × (α → Plane d)
  let Fixed (i : {i // i ∉ L}) := {x : D | x.2 i.val = x.1.2 i.val}
  let Eqn (z : ℂ) := {x : D | product (s x.1.1) M x.2 z = product (s x.1.1) L x.1.2 z}
  have graph : (Function.uncurry T).graph = (⋂ i, Fixed i) ∩ ⋂ z, Eqn z := by
    ext ⟨⟨y, p⟩, q⟩
    rw [Function.mem_graph, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iInter]
    constructor
    · rintro rfl
      exact ⟨fun i => (ht y).fixed p i.val i.property, (ht y).factors p⟩
    rintro ⟨hf, he⟩
    funext i
    by_cases hi : i ∈ L
    · refine product_unique (s y) ((hs y).perm (ht y).perm) ?_ i ((ht y).perm.mem_iff.mp hi)
      intro j _
      exact ((ht y).factors p _).trans (Eq.symm (he _))
    exact ((ht y).fixed p i hi).trans (Eq.symm (hf ⟨i, hi⟩))
  have hv' : ∀ i, Continuous fun x : D => (s x.1.1 i).v :=
    fun i => (hv i).comp continuous_fst.fst
  have hr' : ∀ i, Continuous fun x : D => (s x.1.1 i).r :=
    fun i => (hr i).comp continuous_fst.fst
  apply continuous_of_isClosed_graph
  rw [graph]
  refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun z => ?_)
  · exact isClosed_eq ((continuous_apply i.val).comp continuous_snd)
      ((continuous_apply i.val).comp continuous_fst.snd)
  exact isClosed_eq (varying_product hv' hr' M continuous_snd z)
    (varying_product hv' hr' L continuous_fst.snd z)

end Kpz.Profile.Scatter
