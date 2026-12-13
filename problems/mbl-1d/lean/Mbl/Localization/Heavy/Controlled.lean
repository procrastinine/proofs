module

public import Mbl.Localization.Heavy.LocalRotation

/-!
# Gates sharing diagonal controls

Two operators can act on disjoint regions while reading the same
boundary labels. They commute provided neither changes any of the
labels read by the other. This fact is needed when the two children
of a split interval use the spins of the separating block as controls.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory Mbl.Memory.ProductSystem Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


variable {I : Type*} {σ : I → Type*} {S T U V : Finset I} {A B : Op σ}

/-- The operator is supported on U and changes only the coordinates in S. -/
structure Controlled (S U : Finset I) (A : Op σ) : Prop extends OnSites U A where
  changes : ∀ x y, A x y ≠ 0 → Outside S x y

namespace Controlled

variable [DecidableEq I] [Fintype I] [∀ i, Fintype (σ i)]

/-- Disjoint changes force the intermediate state in every nonzero
matrix product entry, even when the controls overlap. -/
lemma path (ha : Controlled S U A) (hb : Controlled T V B)
    (hst : Disjoint S T) (x y : Config σ) :
    (A * B) x y = A x (fun i => if i ∈ S then y i else x i) *
      B (fun i => if i ∈ S then y i else x i) y := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single_of_mem _ (mem_univ _) ?_
  intro z _ hz
  by_contra hn
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hn
  apply hz
  funext i
  by_cases hi : i ∈ S
  · exact (hb.changes _ _ hy i (disjoint_left.mp hst hi)).trans (ite_eq_left hi).symm
  · exact (ha.changes _ _ hx i hi).symm.trans (ite_eq_right hi).symm

lemma external_zero (ha : Controlled S U A) (hb : Controlled T V B)
    {x y : Config σ} (he : ¬ Outside (S ∪ T) x y) : (A*B) x y = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun z _ => ?_
  by_contra hn
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hn
  exact he (((ha.changes _ _ hx).mono subset_union_left).trans
    ((hb.changes _ _ hy).mono subset_union_right))

variable [∀ i, DecidableEq (σ i)]

omit [Fintype I] [∀ i, Fintype (σ i)] in
lemma opposite (ha : Controlled S U A) (hst : Disjoint S T) (htu : Disjoint T U)
    (x y : Config σ) (hxy : Outside (S ∪ T) x y) :
    A (fun i => if i ∈ T then y i else x i) y =
      A x (fun i => if i ∈ S then y i else x i) := by
  let z : Config σ := fun i => if i ∈ S then y i else x i
  let g : Relabel σ := fun i => if i ∈ T then Equiv.swap (x i) (y i) else Equiv.refl _
  have hg : ∀ i ∈ U, ∀ v, g i v = v := fun i hi v => by
    simp [g, disjoint_right.mp htu hi]
  have hx : relabel g x = fun i => if i ∈ T then y i else x i := by
    funext i
    by_cases hi : i ∈ T <;> simp [g,relabel,hi]
  have hz : relabel g z = y := by
    funext i
    by_cases hi : i ∈ T
    · simp [g,relabel,z,hi,disjoint_right.mp hst hi]
    · by_cases hj : i ∈ S
      · simp [g,relabel,z,hi,hj]
      · simp [g,relabel,z,hi,hj,hxy i (by simp [hi,hj])]
  simpa only [hx,hz] using ha.fixed g hg x z

/-- The only forbidden overlaps are those involving at least one
active coordinate. A common set of control spins causes no problem. -/
theorem commute (ha : Controlled S U A) (hb : Controlled T V B)
    (hsu : S ⊆ U) (hsv : Disjoint S V) (htu : Disjoint T U) : Commute A B := by
  have hst : Disjoint S T := htu.symm.mono_left hsu
  apply Matrix.ext
  intro x y
  by_cases hxy : Outside (S ∪ T) x y
  · have hyx : Outside (T ∪ S) x y := by rwa [union_comm]
    rw [ha.path hb hst, hb.path ha hst.symm, ha.opposite hst htu x y hxy,
      hb.opposite hst.symm hsv x y hyx, mul_comm]
  · rw [ha.external_zero hb hxy, hb.external_zero ha (by rwa [union_comm])]

end Controlled

end Mbl.Localization.Heavy
