import Kpz.Profile.WaveExchangeRelation
import Kpz.Profile.ScatterExterior

/-!
# Occupation numbers and the cyclicity of an exterior column
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


namespace Exterior

variable {n : ℕ} (w : Fin n ≃ WIdx d a) (ha : a ≤ d)

/-- Number of occupied colours outside the first `a`. -/
def count (x : Fin n) : ℕ := ((w x).val \ (firstSubset ha).val).card

lemma count_top : count w ha (w.symm (firstSubset ha)) = 0 := by simp [count]

lemma move {i j : Fin d} {x y : Fin n} (h : wedgeE w j i x y ≠ 0) :
    count w ha x + (if a ≤ i.val then 1 else 0) =
    count w ha y + (if a ≤ j.val then 1 else 0) := by
  rw [wedgeE_apply] at h
  split_ifs at h with ht
  · obtain ⟨hi,hj,hij⟩ := ht
    have hc (S : Finset (Fin d)) (k : Fin d) (hk : k ∈ S) :
        (S \ (firstSubset ha).val).card =
        (S.erase k \ (firstSubset ha).val).card + (if a ≤ k.val then 1 else 0) := by
      have he : S.erase k \ (firstSubset ha).val = (S \ (firstSubset ha).val).erase k := by
        ext
        simp [and_assoc]
      rw [he]
      split_ifs with hv
      · exact (card_erase_add_one (mem_sdiff.mpr
          ⟨hk,mt (firstSubset_mem ha k).mp (not_lt.mpr hv)⟩)).symm
      · rw [erase_eq_of_notMem (by simp [firstSubset_mem,lt_of_not_ge hv]),add_zero]
    rw [count,count,hc _ _ hj,hc _ _ hi,hij,add_right_comm]
  contradiction

lemma hit {i j : Fin d} {x y : Fin n}
    (hi : i ∈ (w y).val) (hj : j ∈ (w x).val)
    (he : (w y).val.erase i = (w x).val.erase j) :
    wedgeE w j i x y ≠ 0 ∧
      wedgeE w j i *ᵥ Pi.single y 1 = (wedgeE w j i x y) • Pi.single x 1 := by
  constructor
  · rw [wedgeE_apply,ite_eq_left ⟨hi,hj,he⟩]
    exact mul_ne_zero (jsg_ne_zero _ _) (jsg_ne_zero _ _)
  rw [mulVec_single_one]
  funext z
  change wedgeE w j i z y = _
  by_cases h : z = x
  · simp [h]
  simp only [Pi.smul_apply,Pi.single_eq_of_ne h, smul_zero]
  rw [wedgeE_apply,ite_eq_right]
  rintro ⟨_,hz,hz'⟩
  apply h
  apply w.injective
  apply Subtype.ext
  rw [← insert_erase hz, ← insert_erase hj, ← hz', he]

lemma predecessor (x : Fin n) (hx : w x ≠ firstSubset ha) :
    ∃ (y : Fin n) (i j : Fin d), count w ha y < count w ha x ∧
      wedgeE w j i x y ≠ 0 ∧
      wedgeE w j i *ᵥ Pi.single y 1 = wedgeE w j i x y • Pi.single x 1 := by
  have hs {A B : WIdx d a} (h : A ≠ B) : ∃ i, i ∈ A.val ∧ i ∉ B.val := by
    by_contra! hc
    exact h (Subtype.ext (eq_of_subset_of_card_le hc (by rw [A.property,B.property])))
  obtain ⟨i,hi,hi'⟩ := hs (Ne.symm hx)
  obtain ⟨j,hj,hj'⟩ := hs hx
  have hn : i ∉ (w x).val.erase j := fun h => hi' (mem_of_mem_erase h)
  let y : Fin n := w.symm ⟨insert i ((w x).val.erase j),by
    rw [card_insert_of_notMem hn,card_erase_add_one hj,(w x).property]⟩
  have hy : (w y).val = insert i ((w x).val.erase j) := by simp [y]
  have ht := hit w (x := x) (y := y) (i := i) (by rw [hy]; simp) hj
    (by rw [hy,erase_insert hn])
  refine ⟨y,i,j,?_,ht⟩
  have hm := move w ha ht.1
  rw [ite_eq_right (not_le.mpr ((firstSubset_mem ha i).mp hi)),
    ite_eq_left (le_of_not_gt (mt (firstSubset_mem ha j).mpr hj'))] at hm
  omega

lemma cyclic : Cyclic (exteriorColumn w ha).X (wedgeVector w ha) := by
  intro K hv hK v
  have hall (m : ℕ) : ∀ x : Fin n, count w ha x = m → Pi.single x (1:ℂ) ∈ K := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x h
      by_cases hx : w x = firstSubset ha
      · rw [← w.symm_apply_apply x,hx]
        exact hv
      obtain ⟨y,i,j,hy,hne,he⟩ := predecessor w ha x hx
      have hy' := ih _ (hy.trans_eq h) y rfl
      have hm : wedgeE w j i *ᵥ Pi.single y 1 ∈ K := hK i j _ hy'
      rw [he] at hm
      exact (K.smul_mem_iff hne).mp hm
  have he : v = ∑ x, v x • Pi.single x (1:ℂ) := by
    ext x
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact K.sum_mem fun x _ => K.smul_mem _ (hall _ x rfl)

def column : RectangleModule (Fin n) d a 1 :=
  { exteriorColumn w ha with cyclic := cyclic w ha }

end Exterior


end Kpz.Profile.Scatter
