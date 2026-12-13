module

public import Mbl.Heisenberg.Trees.Contact

/-!
# Thinning a list of contacts

The separating cells increase by at least one at each step. Splitting
the list by index modulo 10R+12 leaves the prescribed buffer even after
allowing the first and last segments to reach the active cells.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree.Point

open Finset

variable {b : Grid} {d : Bool} {u : List (Point b)} {a c : Point b}

structure Sound (d : Bool) (a : Point b) : Prop where
  valid : a.g.Valid
  active : axis d a.x ∈ a.g.change
  end_le : (view d a.g.span).hi ≤ a.e

lemma climb (h : u.Pairwise Earlier) (i n : ℕ) (hi : i < u.length)
    (hn : i+n+1 < u.length) :
    u[i].e + (n:ℤ) < u[i+n+1].z := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero,add_zero] using
      (List.pairwise_iff_getElem.mp h i (i+1) hi hn (by omega)).reach
  | succ n ih =>
    specialize ih (by omega)
    have hh := (List.pairwise_iff_getElem.mp h (i+n+1) (i+(n+1)+1)
      (by omega) hn (by omega)).strict
    omega

lemma spaced (h : u.Pairwise Earlier) (i j : ℕ) (hi : i < u.length) (hj : j < u.length)
    (hs : i+212 ≤ j) : u[i].e + 10*R+10 < u[j].x := by
  have ha := climb h i 210 hi (by omega)
  have hb := (List.pairwise_iff_getElem.mp h (i+210+1) j (by omega) hj (by omega)).start
  unfold R
  omega

def slice (u : List (Point b)) (k : ℕ) : List (Key b) :=
  ((u.zipIdx.filter fun p => decide (p.2 % 212 = k)).map fun p => p.1.g)

lemma slice_mem {k : ℕ} {g : Key b} (hg : g ∈ slice u k) : ∃ a ∈ u, a.g = g := by
  obtain ⟨⟨a,i⟩,ha,rfl⟩ := List.mem_map.mp hg
  have h := List.mem_zipIdx (List.mem_filter.mp ha).1
  exact ⟨a,by rw [h.2.2]; exact List.getElem_mem _,rfl⟩

lemma slice_ordered (h : u.Pairwise Earlier) (hs : ∀ a ∈ u, Sound d a) (k : ℕ) :
    Key.Ordered (slice u k) := by
  suffices hr : (slice u k).Pairwise
      (fun g h => if d then Key.Rightward g h else Key.Leftward g h) by
    cases d
    · exact .inr hr
    · exact .inl hr
  rw [slice,List.pairwise_map,List.pairwise_filter,List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.getElem_zipIdx,List.getElem_zipIdx]
  simp only [zero_add,decide_eq_true_eq]
  intro hi' hj'
  have he := hi'.trans hj'.symm
  have hstep : i+212 ≤ j := by omega
  rw [List.length_zipIdx] at hi hj
  have hx := spaced h i j hi hj hstep
  have hl := (hs _ (List.getElem_mem hi)).end_le
  have ha := (hs _ (List.getElem_mem hj)).active
  cases d
  · simp only [view,axis,Bool.false_eq_true,↓reduceIte] at hl ha ⊢
    exact ⟨_,ha,by omega⟩
  · simp only [view,axis,↓reduceIte] at hl ha ⊢
    exact ⟨_,ha,by omega⟩

def debit (loss : Key b → ℝ) (u : List (Point b)) := (u.map fun a => loss a.g).sum

@[simp] lemma debit_append (loss : Key b → ℝ) (u v : List (Point b)) :
    debit loss (u ++ v) = debit loss u + debit loss v := by simp [debit]

lemma debit_merge (loss : Key b → ℝ) (d : Bool) (I J : Span) (u v : List (Point b)) :
    debit loss (merge d I J u v) = debit loss u + debit loss v := by
  rw [← debit_append]
  exact ((merge_perm d I J u v).map _).sum_eq

private lemma sum_slices_aux (loss : Key b → ℝ) (L : List (Point b × ℕ)) :
    (∑ k ∈ range 212, ((L.filter fun p => decide (p.2 % 212 = k)).map
      (fun p => loss p.1.g)).sum) = (L.map (fun p => loss p.1.g)).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hc (k : ℕ) :
        (((p::L).filter fun x => decide (x.2 % 212 = k)).map (fun x => loss x.1.g)).sum =
          (if p.2 % 212 = k then loss p.1.g else 0) +
            ((L.filter fun x => decide (x.2 % 212 = k)).map (fun x => loss x.1.g)).sum := by
      by_cases h : p.2 % 212 = k <;> simp [h]
    simp only [hc,sum_add_distrib,ih,List.map_cons,List.sum_cons]
    simp [Nat.mod_lt _ (by decide : 0 < 212)]

lemma sum_slices (loss : Key b → ℝ) (u : List (Point b)) :
    (∑ k ∈ range 212, ((slice u k).map loss).sum) = debit loss u := by
  have hf : (u.zipIdx.map (fun p => loss p.1.g)).sum = debit loss u := by
    unfold debit
    conv => rhs; rw [← List.zipIdx_map_fst 0 u,List.map_map]
    rfl
  simp only [slice,List.map_map]
  exact (sum_slices_aux loss u.zipIdx).trans hf

theorem debit_le (loss : Key b → ℝ) {z : ℝ} (h : u.Pairwise Earlier)
    (hs : ∀ a ∈ u, Sound d a)
    (ht : ∀ v : List (Key b), Key.Ordered v → (∀ g ∈ v, ∃ a ∈ u, a.g = g) →
      (v.map loss).sum ≤ z) : debit loss u ≤ 212*z := by
  rw [← sum_slices]
  have h₀ := sum_le_sum (s := range 212)
    (fun k _ => ht (slice u k) (slice_ordered h hs _) (fun _ hg => slice_mem hg))
  simpa [sum_const,nsmul_eq_mul] using h₀

end Mbl.Heisenberg.Rotation.Tree.Point
