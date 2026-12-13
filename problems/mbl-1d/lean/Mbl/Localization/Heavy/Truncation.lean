module

public import Mbl.Localization.Heavy.ColumnRank
public import Mbl.Localization.Heavy.Locality

/-!
# Simultaneous finite-rank approximation of all columns

For any chosen cut a single circuit truncation yields low-rank
approximants to every column. Both the approximation error and rank
are independent of the two exterior dimensions.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory Mbl.Memory.ProductSystem Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


open Entanglement Circuit

variable {I : Type*} [DecidableEq I] [Fintype I] {σ : I → Type*}
    [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    {A B : Op σ} {l : List (Gate σ)}

omit [∀ i, DecidableEq (σ i)] in
lemma column_mass (M : Finset I) (A : Op σ) (x : Config σ) :
    frobSq (cutColumn M A x) = ∑ y, ‖A y x‖^2 := by
  rw [← (siteCut σ M).symm.sum_comp (fun y => ‖A y x‖^2), Fintype.sum_prod_type]
  rfl

theorem column_unit (M : Finset I) (ha : A ∈ unitary (Op σ)) (x : Config σ) :
    frobSq (cutColumn M A x) = 1 := by
  rw [column_mass, gram_column_norm, ← star_eq_conjTranspose, (Unitary.mem_iff.mp ha).1,
    one_apply_eq, Complex.one_re]

theorem column_distance (M : Finset I) (A B : Op σ) (x : Config σ) :
    frobSq (cutColumn M A x - cutColumn M B x) ≤ ‖A-B‖^2 := by
  change frobSq (cutColumn M (A-B) x) ≤ _
  rw [column_mass]
  simpa only [Matrix.mul_one] using Entanglement.column_bound (A-B) (V := 1) (one_mem _) x

/-- All basis columns have a rank bounded by the Hilbert dimension of
the retained neighborhood up to the same operator-norm truncation error. -/
theorem Hierarchy.truncation (h : Hierarchy l) (M S : Finset I) :
    ∃ V ∈ unitary (Op σ), ∀ x : Config σ,
      (cutColumn M V x).rank ≤ Fintype.card ((i : S) → σ i.val) ∧
      frobSq (cutColumn M (product Gate.op l) x - cutColumn M V x) ≤
        (Hierarchy.cutTail l M S)^2 := by
  obtain ⟨A,B,C,ha,hb,hc,he⟩ := h.cut_factors M S
  let L := retain (Hierarchy.keepCut M S) l
  refine ⟨_,product_unitary Gate.unit L,fun x => ⟨?_,?_⟩⟩
  · rw [show product Gate.op L = A*B*C from he]
    exact cut_rank ha hb hc x
  · exact (column_distance M _ _ x).trans (pow_le_pow_left₀ (norm_nonneg _)
      (delete Gate.unit l (Hierarchy.keepCut M S)) _)

end Mbl.Localization.Heavy
