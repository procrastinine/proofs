module

public import Mbl.Localization.Heavy.CutFactors
public import Mbl.Localization.Entanglement.AllSites

/-!
# Schmidt rank after a local crossing gate

One-sided unitaries can change the Schmidt vectors without changing
their number. After a gate supported on S, each product-basis column
is a sum of at most as many products as there are configurations on S.
The proof gives an explicit factorization through the allowed changes.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory Mbl.Memory.ProductSystem Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


open Entanglement

variable {I : Type*} [DecidableEq I] {σ : I → Type*}
    {M S : Finset I} {A B C : Op σ}

/-- The coefficient matrix of a column at a chosen partition. -/
def cutColumn (M : Finset I) (A : Op σ) (x : Config σ) :
    Matrix ((i : M) → σ i.val) ((i : {j // j ∉ M}) → σ i.val) ℂ :=
  Matrix.of fun i j => A ((siteCut σ M).symm (i,j)) x

lemma merge (M : Finset I) (x y : Config σ) :
    (siteCut σ M).symm ((siteCut σ M x).1,(siteCut σ M y).2) =
      fun i => if i ∈ M then x i else y i := by
  funext i
  by_cases hi : i ∈ M <;> simp [siteCut,hi]

variable [Fintype I] [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]

/-- An entry of the product of two one-sided operators is separable
as a function of the left and right output labels at fixed input. -/
theorem product_entry (ha : OnSites M A) (hb : OnSites (univ \ M) B)
    (x y : Config σ) :
    (A*B) x y =
      A ((siteCut σ M).symm ((siteCut σ M x).1,(siteCut σ M y).2)) y *
      B ((siteCut σ M).symm ((siteCut σ M y).1,(siteCut σ M x).2)) y := by
  have hd : Disjoint M (univ \ M) := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have hc : Controlled M M A := ⟨ha,ha.support⟩
  have he : Outside (M ∪ (univ \ M)) x y :=
    fun i hi => False.elim (hi (by simp))
  rw [ha.disjoint_mul hb hd, ← hc.opposite hd hd.symm x y he, merge, merge]
  have hs : (fun i => if i ∈ univ \ M then y i else x i) =
      (fun i => if i ∈ M then x i else y i) := by
    funext i
    by_cases hi : i ∈ M <;> simp [hi]
  rw [hs]

omit [∀ i, DecidableEq (σ i)] in
lemma allowed_dimension (x : Config σ) (S : Finset I)
    [DecidablePred (fun y => Outside S y x)] :
    Fintype.card {y // Outside S y x} ≤ Fintype.card ((i : S) → σ i.val) := by
  let f : {y // Outside S y x} → ((i : S) → σ i.val) := fun y i => y.val i.val
  refine Fintype.card_le_of_injective f ?_
  intro y z he
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ S
  · exact congrFun he ⟨i,hi⟩
  · exact (y.property i hi).trans (z.property i hi).symm

theorem cut_rank (ha : OnSites M A) (hb : OnSites (univ \ M) B)
    (hc : OnSites S C) (x : Config σ) :
    (cutColumn M (A*B*C) x).rank ≤ Fintype.card ((i : S) → σ i.val) := by
  classical
  let e := siteCut σ M
  let P := {y // Outside S y x}
  let L : Matrix ((i : M) → σ i.val) P ℂ :=
    Matrix.of fun i y => A (e.symm (i,(e y.val).2)) y.val
  let R : Matrix P ((i : {j // j ∉ M}) → σ i.val) ℂ :=
    Matrix.of fun y j => B (e.symm ((e y.val).1,j)) y.val * C y.val x
  have hh : cutColumn M (A*B*C) x = L * R := by
    ext i j
    rw [cutColumn, of_apply, Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective (fun y : P => y.val) Subtype.val_injective _ _ ?_ ?_
    · intro y hy
      have hz : C y x = 0 := by
        by_contra hn
        exact hy ⟨⟨y,hc.support _ _ hn⟩,rfl⟩
      rw [hz, mul_zero]
    · intro y
      simp only [L, R, e, of_apply, product_entry ha hb, Equiv.apply_symm_apply, mul_assoc]
  rw [hh]
  exact (rank_mul_le L R).trans ((min_le_of_left_le (rank_le_card_width L)).trans
    (allowed_dimension x S))

end Mbl.Localization.Heavy
