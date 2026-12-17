import Kpz.Yangian.AdjointWeight

/-!
# Fundamental adjoint labels from the Cartan matrices

The fundamental coordinates of the highest root are the Cartan
matrix times its simple coordinates. For the two unbounded series
with a fundamental adjoint node, the sparse rows can be summed
symbolically. The exceptional matrices are finite.
-/

namespace Kpz.Yangian.Dynkin

/-- The highest root paired against a simple coroot. -/
def label (T : Dynkin) (i : ℕ) : ℤ :=
  ∑ j : Fin T.rank, (T.mark (j.val+1) : ℤ) * T.cartan i (j.val+1)

private def atNode (T : Dynkin) (a : ℕ) (j : Fin T.rank) : ℤ :=
  if j.val+1 = a then T.mark a else 0

private lemma sum_node (T : Dynkin) (a : ℕ) :
    (∑ j, atNode T a j) = if 1 ≤ a ∧ a ≤ T.rank then (T.mark a : ℤ) else 0 := by
  split_ifs with h
  · let k : Fin T.rank := ⟨a-1,by omega⟩
    rw [Finset.sum_eq_single k]
    · have he : k.val+1 = a := by dsimp [k]; omega
      simp [atNode,he]
    · intro j _ hj
      rw [atNode,ite_eq_right]
      exact fun he => hj (Fin.ext (by dsimp [k]; omega))
    · simp
  exact Finset.sum_eq_zero fun j _ => by rw [atNode,ite_eq_right]; omega

private lemma atNode_eq (T : Dynkin) (a : ℕ) (j : Fin T.rank) :
    atNode T a j = if j.val+1 = a then (T.mark (j.val+1) : ℤ) else 0 := by
  by_cases h : j.val+1 = a <;> simp [atNode,h]

lemma label_B {r i : ℕ} (hr : 3 ≤ r) (hi : 1 ≤ i) (ht : i ≤ r) :
    (B r).label i = if i = 2 then 1 else 0 := by
  have he (j : Fin (B r).rank) :
      ((B r).mark (j.val+1) : ℤ) * (B r).cartan i (j.val+1) =
        2 * atNode (B r) i j - (if i = r then 2 else 1) * atNode (B r) (i-1) j -
          atNode (B r) (i+1) j := by
    simp only [cartan,atNode_eq]
    split_ifs <;> omega
  simp only [label,he,Finset.sum_sub_distrib,← Finset.mul_sum,sum_node]
  simp only [rank,mark]
  split_ifs <;> norm_num <;> omega

set_option maxHeartbeats 1200000 in
lemma label_D {r i : ℕ} (hr : 4 ≤ r) (hi : 1 ≤ i) (ht : i ≤ r) :
    (D r).label i = if i = 2 then 1 else 0 := by
  let p := if i = r then r-2 else i-1
  let q := if i+1 < r then i+1 else 0
  let f := if i+2 = r then r else 0
  have he (j : Fin (D r).rank) :
      ((D r).mark (j.val+1) : ℤ) * (D r).cartan i (j.val+1) =
        2 * atNode (D r) i j - atNode (D r) p j - atNode (D r) q j - atNode (D r) f j := by
    have hj : j.val < r := j.isLt
    simp [cartan,branch,atNode_eq,p,q,f]
    split_ifs <;> first | contradiction | omega
  simp only [label,he,Finset.sum_sub_distrib,← Finset.mul_sum,sum_node]
  have hc : i = 1 ∨ (i = 2 ∧ r = 4) ∨ (i = 2 ∧ 5 ≤ r) ∨
      (3 ≤ i ∧ i+2 < r) ∨ (3 ≤ i ∧ i+2 = r) ∨ i+1 = r ∨ i = r := by omega
  rcases hc with h | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩ | h | h <;>
    simp (disch := omega) only [rank,p,q,f,mark,ite_eq_left,ite_eq_right] <;> norm_num

lemma adjoint_rank {T : Dynkin} (hv : T.Valid) (ha : 1 ≤ T.adjoint) : 2 ≤ T.rank := by
  cases T <;> simp only [Valid,rank,adjoint] at * <;> omega

theorem label_adjoint {T : Dynkin} (hv : T.Valid) (ha : 1 ≤ T.adjoint) :
    ∀ i : Fin T.rank, T.label (i.val+1) = if i.val+1 = T.adjoint then 1 else 0 := by
  cases T with
  | A _ | C _ => simp [adjoint] at ha
  | B r =>
    have hr : 3 ≤ r := by by_contra h; simp [adjoint,h] at ha
    intro i
    rw [label_B hr (by omega) i.isLt,adjoint,ite_eq_left hr]
  | D r =>
    intro i
    exact label_D hv (by omega) i.isLt
  | E6 | E7 | E8 | F4 | G2 => decide

end Kpz.Yangian.Dynkin
