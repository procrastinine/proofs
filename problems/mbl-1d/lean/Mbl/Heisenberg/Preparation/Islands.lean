module

public import Mbl.Heisenberg.Preparation.Projector

/-!
# Isolating small groups of classical levels

Growing a ball by one gap width either produces a separated set or
adds a new label. The dimension therefore bounds the final radius.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator

namespace Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ℝ} {s t : Finset ι} {δ r : ℝ} {A : Mat ι}

omit [Fintype ι] in
lemma Separated.union (hs : Separated e s δ) (ht : Separated e t δ) :
    Separated e (s ∪ t) δ := by
  intro i hi j hj
  rcases mem_union.mp hi with hi | hi
  · exact hs _ hi _ (fun h => hj (mem_union_left _ h))
  exact ht _ hi _ (fun h => hj (mem_union_right _ h))

omit [DecidableEq ι] in
lemma exists_separated (e : ι → ℝ) (hδ : 0 < δ) (x : ι) :
    ∃ s : Finset ι, x ∈ s ∧ Separated e s δ ∧ ∀ i ∈ s, |e i-e x| ≤ dim ι * δ := by
  classical
  let S := fun n : ℕ => univ.filter fun i => |e i-e x| ≤ (n:ℝ) * δ
  have mem (n : ℕ) (i : ι) : i ∈ S n ↔ |e i-e x| ≤ (n:ℝ) * δ := by simp [S]
  have h₀ (n : ℕ) : x ∈ S n := (mem n x).mpr (by rw [sub_self,abs_zero]; positivity)
  by_contra hn
  have grow (n : ℕ) (hn' : n ≤ Fintype.card ι) : n < (S n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨_,h₀ _⟩
    | succ n ih =>
      have hs : ¬ Separated e (S n) δ := fun h => hn ⟨S n, h₀ n,h,fun i hi =>
        ((mem n i).mp hi).trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (by omega : n ≤ Fintype.card ι)) hδ.le)⟩
      unfold Separated at hs
      push Not at hs
      obtain ⟨i,hi,j,hj,he⟩ := hs
      have hsub : S n ⊂ S (n+1) := by
        refine ⟨fun k hk => (mem _ _).mpr ?_,fun h => hj (h ((mem _ _).mpr ?_))⟩
        · push_cast
          linarith [(mem _ _).mp hk]
        · push_cast
          linarith [(mem _ _).mp hi,abs_sub_le (e j) (e i) (e x),abs_sub_comm (e j) (e i)]
      exact Nat.lt_of_le_of_lt (ih (by omega)) (card_lt_card hsub)
  exact (card_le_univ _).not_gt (grow _ le_rfl)

namespace Small

variable (h : Small (A-realDiag e) δ r) (f : Frame A)
include h

lemma compare (hs : Separated e s δ) :
    projector e s (A-realDiag e) = f.projection (near e s δ f.E) ∧
    (near e s δ f.E).card = s.card := by
  generalize hB : A-realDiag e = B at *
  have hA : A = realDiag e + B := by rw [← hB,add_sub_cancel]
  clear hB
  subst A
  exact ⟨h.spectral hs f,h.near_card hs f⟩

lemma covers (j : ι) : ∃ i, |e i-f.E j| < δ/2 := by
  have he := (h.compare f (s := univ) (fun _ _ k hk => (hk (mem_univ k)).elim)).2
  obtain ⟨i,_,hi⟩ := mem_near.mp (show j ∈ near e univ δ f.E by
    rw [eq_of_subset_of_card_le (subset_univ _) he.ge]; exact mem_univ _)
  exact ⟨_,hi⟩

lemma singleton {i j : ι} (hs : Separated e {i} δ) (hj : |e i-f.E j| < δ/2) :
    near e {i} δ f.E = {j} := by
  have he := (h.compare f hs).2
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (mem_near.mpr ⟨i,mem_singleton_self _,hj⟩)) (by simpa using he.le)).symm

lemma close_singleton {i j : ι} (hs : Separated e {i} δ) (hj : |e i-f.E j| < δ/2) :
    ‖f.projection {j} - select {i}‖ ≤ r := by
  have he := h.projector_close hs
  rwa [(h.compare f hs).1,h.singleton f hs hj] at he

end Small

end Spectral

end Mbl.Heisenberg
