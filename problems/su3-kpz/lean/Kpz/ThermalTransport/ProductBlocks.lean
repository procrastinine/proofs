import Kpz.ThermalTransport.ProductTrace

/-!
# Renewal products as disjoint invariant blocks

Embedding each factor at its own offset gives a partition into
intervals. Every factor has trace one, and the other factors act
trivially on its interval.
-/

noncomputable section
open Matrix Finset Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent.Sparse
open Kpz.LaxFamily Kpz.Yangian

namespace Kpz.ThermalTransport.Difference

variable {d n m o r l N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}


structure Independent (V : Rep G (Fin d)) (P : Obs d n) (l : ℕ)
    (E : Finset (Fin n)) (L : List (Finset (Fin n))) : Prop where
  pairwise : L.Pairwise Disjoint
  nonempty : ∀ b ∈ L, b.Nonempty
  cover : ∀ i, (∃ b ∈ L, i ∈ b) ↔ i ∈ E
  size : ∀ b ∈ L, b.card ≤ l
  convex : ∀ b ∈ L, ∀ {i j k : Fin n}, i ∈ b → k ∈ b → i ≤ j → j ≤ k → j ∈ b
  factor : ∀ b ∈ L, Factor V P b

def sites (n o m : ℕ) := univ.filter fun i : Fin n => o ≤ i.val ∧ i.val < o+m

theorem mem_sites (i : Fin n) : i ∈ sites n o m ↔ o ≤ i.val ∧ i.val < o+m := by
  simp only [sites,mem_filter,mem_univ,true_and]

theorem sites_size (n o m : ℕ) : (sites n o m).card ≤ m := by
  refine le_trans (b := (range m).card)
    (card_le_card_of_injOn (fun i => i.val-o) ?_ ?_) (card_range m).le
  · intro i hi
    have := (mem_sites _).mp hi
    exact mem_range.mpr (show i.val-o < m by omega)
  · intro i hi j hj hij
    have h₁ := (mem_sites _).mp hi
    have h₂ := (mem_sites _).mp hj
    change i.val-o = j.val-o at hij
    exact Fin.ext (by omega)

variable [NeZero d] {η : Bond d} {h : Two d}

theorem pad_support (A : Obs d m) : OnSites (sites n o m) (padL d 0 n o m A) := by
  intro i hi
  rw [mem_sites] at hi
  by_cases h : i.val < o
  · exact pad_after A i h
  exact pad_before A i (by omega)

theorem pad_invariant {P : Obs d m} (hp : SpinInvariant V P) (ho : o+m ≤ n) :
    SpinInvariant V (padL d 0 n o m P) := by
  intro a
  rw [commute_iff_eq,eq_comm,← sub_eq_zero,← ad_apply,window_ad _ _ ho,ad_apply,
    (hp a).eq,sub_self,map_zero]

theorem pad_tensor (A : Obs d m) (D : Obs d r) (ho : o+(m+r) ≤ n) :
    padL d 0 n o (m+r) (tensor A D) =
      padL d 0 n o m A * padL d 0 n (o+m) r D := by
  rw [tensor,padL_mul ho,pad_nested ho (by omega),pad_nested ho le_rfl,Nat.add_zero]


theorem Independent.extend {P : Obs d n} {L : List (Finset (Fin n))}
    (hp : Independent V P l (sites n (o+m) r) L) (A : Obs d m) (ha : SpinInvariant V A)
    (hn : ntr A = 1) (hl : m ≤ l) (hm : 1 ≤ m) (ho : o+m ≤ n)
    (hs : OnSites (sites n (o+m) r) P) :
    Independent V (padL d 0 n o m A * P) l (sites n o (m+r)) (sites n o m :: L) := by
  have hd : Disjoint (sites n o m) (sites n (o+m) r) := by
    refine disjoint_left.mpr fun i h₁ h₂ => ?_
    rw [mem_sites] at h₁ h₂
    omega
  have h (b) (hb : b ∈ L) : b ⊆ sites n (o+m) r :=
    fun i hi => (hp.cover i).mp ⟨b,hb,hi⟩
  refine ⟨List.pairwise_cons.mpr ⟨fun b hb => hd.mono_right (h b hb),hp.pairwise⟩,
    ?_,?_,?_,?_,?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨⟨o,by omega⟩,(mem_sites _).mpr ⟨le_rfl,by simp only; omega⟩⟩
    exact hp.nonempty b hb
  · intro i
    have h₁ := hp.cover i
    rw [mem_sites] at h₁ ⊢
    constructor
    · rintro ⟨b,hb,hi⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [mem_sites] at hi; omega
      have := h₁.mp ⟨b,hb,hi⟩
      omega
    · intro hi
      by_cases hj : i.val < o+m
      · exact ⟨_,List.mem_cons_self,(mem_sites _).mpr ⟨hi.1,hj⟩⟩
      obtain ⟨b,hb,hb'⟩ := h₁.mpr (by omega)
      exact ⟨b,List.mem_cons_of_mem _ hb,hb'⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (sites_size _ _ _).trans hl
    exact hp.size _ hb
  · intro b hb i j k hi hk hij hjk
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [mem_sites] at hi hk ⊢; omega
    exact hp.convex b hb hi hk hij hjk
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (factor_self (pad_invariant ha ho) (pad_support A)
        ((ntr_pad ho A).trans hn)).right (fun i hi => hs i (disjoint_left.mp hd hi))
    exact (hp.factor b hb).left (fun i hi => pad_support A i (disjoint_left.mp hd.symm (h b hb hi)))

theorem independent_pad (he : η.h = toCfg h) (hi : Invariant V h)
    (β : ℝ) (js : List ℕ) (ho : o+(chain η β js).len ≤ n)
    (hl : ∀ j ∈ js, j+1 ≤ l) :
    ∃ L, Independent V (padL d 0 n o _ (chain η β js).mat) l
      (sites n o (chain η β js).len) L := by
  induction js generalizing o with
  | nil =>
    refine ⟨[],by simp,by simp,?_,by simp,by simp,by simp⟩
    intro i
    refine ⟨by simp, ?_⟩
    intro hi
    have hj : o ≤ i.val ∧ i.val < o+0 := (mem_sites _).mp hi
    omega
  | cons j js ih =>
    let A := interval η β j
    let D := chain η β js
    change o+(A.len+D.len) ≤ n at ho
    have hd : o+A.len+D.len ≤ n := by omega
    obtain ⟨L,hp⟩ := ih hd (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    change ∃ L, Independent V (padL d 0 n o _ (tensor A.mat D.mat)) l
      (sites n o (A.len+D.len)) L
    rw [pad_tensor _ _ ho]
    exact ⟨_,hp.extend A.mat (interval_invariant he hi β j) A.normalized
      (hl _ List.mem_cons_self) (Nat.succ_pos _) (by omega) (pad_support D.mat)⟩

theorem independent_chain (he : η.h = toCfg h) (hi : Invariant V h)
    (β : ℝ) (js : List ℕ) (hr : span js 0 = n) (hl : ∀ j ∈ js, j+1 ≤ l) :
    ∃ L, Independent V ((chain η β js).atLength n) l univ L := by
  have hn : (chain η β js).len = n := (chain_length _ _ _).trans hr
  obtain ⟨L,hp⟩ := independent_pad he hi β js (n:=n) (o:=0) (by omega) hl
  have hu : sites n 0 (chain η β js).len = univ := by
    ext i; simp only [mem_sites,mem_univ,iff_true]; omega
  rw [hu] at hp
  have eq {n : ℕ} (D : Segment d) (hD : D.len = n) : padL d 0 n 0 _ D.mat = D.atLength n := by
    subst n
    rw [padL_apply,Nat.cast_zero,add_zero,toMat_emb,Segment.atLength,dite_eq_left rfl]
  rw [eq _ hn] at hp
  exact ⟨L,hp⟩

end Kpz.ThermalTransport.Difference
