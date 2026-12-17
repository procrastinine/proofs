import Kpz.YangianBoundary.Payload

/-!
# Packing an arbitrary bounded density of extra rapidities

The old extra sites fit on the far half by putting at most m of
them after each ordinary site there. This leaves the first half
strictly homogeneous, with the initial site reserved for one more
insertion.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

namespace Plan

variable {l k : List ℝ} {q m n j : ℕ}

def Packed (q : ℕ) (l : List ℝ) : Prop :=
  ∀ i, 0 < i → i ≤ l.length → ∃ t, i-q ≤ t ∧ t < i ∧ l[t]? = some 0

lemma Packed.spacing (h : Packed (m+1) l) : Spacing (payload l) (m+1) := by
  intro i hi j ha hb
  have hi' : i-2 < l.length := by
    by_contra! h'
    exact hi (by rw [payload,ite_eq_right (by omega : ¬i < 2),List.getElem?_eq_none_iff.mpr h'])
  obtain ⟨t,ht,ht',he⟩ := h (j-2) (by omega) (by omega)
  refine ⟨t+2,by omega,by omega,?_⟩
  rw [payload,ite_eq_right (by omega : ¬t+2 < 2),Nat.add_sub_cancel,he]

lemma Packed.append (h : Packed q l) (hk : Packed q k) : Packed q (l++k) := by
  intro i hi hj
  rw [List.length_append] at hj
  by_cases hu : i ≤ l.length
  · obtain ⟨t,ht,ht',he⟩ := h i hi hu
    exact ⟨t,ht,ht',by rwa [List.getElem?_append_left (by omega : t < l.length)]⟩
  obtain ⟨t,ht,ht',he⟩ := hk (i-l.length) (by omega) (by omega)
  refine ⟨l.length+t,by omega,by omega,?_⟩
  rw [List.getElem?_append_right (by omega : l.length ≤ l.length+t),Nat.add_sub_cancel_left,he]

lemma Packed.block (u : ℝ) (h : j ≤ m) : Packed (m+1) (0::List.replicate j u) := by
  intro i hi hj
  rw [List.length_cons,List.length_replicate] at hj
  exact ⟨0,by omega,hi,rfl⟩

lemma Packed.pure (m n : ℕ) : Packed (m+1) (List.replicate n 0) := by
  intro i hi hj
  rw [List.length_replicate] at hj
  exact ⟨i-1,by omega,by omega,by rw [List.getElem?_replicate,ite_eq_left (by omega)]⟩

lemma pack (u : ℝ) (hj : j ≤ m*n) :
    ∃ l, Packed (m+1) l ∧ l.Perm (List.replicate n 0 ++ List.replicate j u) := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    exact ⟨[],Packed.pure m 0,List.Perm.refl []⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hj
    obtain ⟨l,hl,he⟩ := ih (j := j-m) (by omega)
    let a := min j m
    have ha : a ≤ m := min_le_right _ _
    refine ⟨(0::List.replicate a u)++l,(Packed.block u ha).append hl,?_⟩
    rw [List.cons_append,List.replicate_succ]
    apply List.Perm.cons
    apply (he.append_left (List.replicate a u)).trans
    rw [← List.append_assoc]
    apply (List.perm_append_comm.append_right _).trans
    rw [List.append_assoc,← List.replicate_add,show a+(j-m) = j by unfold a; omega]
    exact List.Perm.refl _

lemma packed_word (u : ℝ) (hj : j ≤ m*n) :
    ∃ l : List ℝ, Spacing (payload (List.replicate n 0 ++ l)) (m+1) ∧
      TwoValues (payload (List.replicate n 0 ++ l)) u ∧
      (List.replicate n 0 ++ l).Perm (List.replicate (2*n) 0 ++ List.replicate j u) := by
  obtain ⟨l,hl,he⟩ := pack u hj
  have e : (List.replicate n 0 ++ l).Perm
      (List.replicate (2*n) 0 ++ List.replicate j u) := by
    rw [two_mul,List.replicate_add,List.append_assoc]
    exact he.append_left _
  refine ⟨l,((Packed.pure m n).append hl).spacing,payload_values ?_,e⟩
  intro v hv
  have := e.mem_iff.mp hv
  simp only [List.mem_append,List.mem_replicate] at this
  tauto

lemma payload_agree (l k : List ℝ) {r : ℕ} (ha : 2*r ≤ n) (hb : 2*r ≤ m)
    (i : ℕ) (hi : i < 2*r) :
    payload (List.replicate n 0 ++ l) i = payload (List.replicate m 0 ++ k) i := by
  unfold payload
  split
  · rfl
  rw [List.getElem?_append_left (by simp;omega : i-2 < (List.replicate n (0:ℝ)).length),
      List.getElem?_append_left (by simp;omega : i-2 < (List.replicate m (0:ℝ)).length),
      List.getElem?_replicate,List.getElem?_replicate,
      ite_eq_left (by omega : i-2 < n),ite_eq_left (by omega : i-2 < m)]

end Plan

end Kpz.Yangian.BoundaryRow
