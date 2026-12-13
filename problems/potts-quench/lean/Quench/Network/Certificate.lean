module

public import Quench.Network.Window

/-!
# An open vertical column for every site and at least one copy of every positive bond
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Slab

open scoped Classical
open Potts Matrix Filter Topology

variable {J E C : Type*} {n L K m r : ℕ} {d : ℝ}

variable (P : Network J E) (n L K : ℕ)

def test : (J ⊕ E) → Finset (Edge n J E) → ℝ
  | .inl j, ω => if bundle n L K (.inl j) ⊆ ω then 1 else 0
  | .inr e, ω => if 0 < P.exchange e then (if ω.Nonempty then 1 else 0) else 1

theorem test_range (i : J ⊕ E) (ω : Finset (Edge n J E)) :
    test P n L K i ω ∈ Set.Icc (0:ℝ) 1 := by
  cases i <;> simp only [test] <;> split_ifs <;> norm_num

variable [Fintype J] [Fintype E]

def good (ω : Finset (Edge n J E)) : ℝ :=
  ∏ i : J ⊕ E, test P n L K i (ω ∩ bundle n L K i)

theorem good_le (ω : Finset (Edge n J E)) : good P n L K ω ≤ 1 := by
  refine (prod_le_prod₀ (fun i _ => (test_range P n L K i _).1)
    (fun i _ => (test_range P n L K i _).2)).trans_eq ?_
  simp

variable {P n L K} {ω : Finset (Edge n J E)}

theorem vertical (h : good P n L K ω ≠ 0) {t : Fin n} (ht : t ∈ window n L K)
    (j : J) : (t,Sum.inl j) ∈ ω := by
  by_contra hh
  refine h (prod_eq_zero (mem_univ (.inl j)) ?_)
  have hn : ¬bundle n L K (Sum.inl j) ⊆ ω ∩ bundle n L K (.inl j) :=
    fun hsub => hh (mem_inter.mp (hsub (mem_product.mpr ⟨ht,mem_singleton_self _⟩))).1
  simp [test,hn]

theorem horizontal (h : good P n L K ω ≠ 0) {e : E} (he : 0 < P.exchange e) :
    ∃ t ∈ window n L K, (t,Sum.inr e) ∈ ω := by
  have hh : (ω ∩ bundle n L K (.inr e)).Nonempty := by
    by_contra hn
    exact h (prod_eq_zero (mem_univ (.inr e)) (by simp [test,he,hn]))
  obtain ⟨⟨t,i⟩,ht⟩ := hh
  obtain ⟨hw,hb⟩ := mem_inter.mp ht
  obtain ⟨ht,hi⟩ := mem_product.mp hb
  obtain rfl : i = .inr e := mem_singleton.mp hi
  exact ⟨t,ht,hw⟩

theorem climb (h : good P n L K ω ≠ 0) (j : J) {a b : Fin (n+1)}
    (ha : L ≤ a.val) (hb : b.val ≤ L+K) (hab : a.val ≤ b.val) :
    links (ends P) ω (a,j) (b,j) := by
  let R := links (ends P) ω
  have aux (k : ℕ) (h₁ : k ≤ n) (h₂ : k ≤ L+K) (h₃ : a.val ≤ k) :
      R (a,j) (⟨k,Nat.lt_succ_of_le h₁⟩,j) := by
    induction k, h₃ using Nat.le_induction with
    | base => exact R.refl' _
    | succ k hk ih =>
      let t : Fin n := ⟨k,h₁⟩
      have he := vertical h (t := t) (mem_window.mpr ⟨ha.trans hk,h₂⟩) j
      have hs := links_le.mp (le_refl R) _ he
      exact R.trans' (ih (by omega) (by omega)) (R.symm' hs)
  exact aux b.val (Nat.le_of_lt_succ b.isLt) hb hab

theorem wires (hc : P.Connected) (h : good P n L K ω ≠ 0)
    (hc' : ω ⊆ slab n L K) (C : Type*) [Fintype C] [Nonempty C] (hd : 0 < d) :
    (cuts P C hd n).possible (L+K) ω := by
  have eq : (ω.filter fun e => (cuts P C hd n).step e < L+K) = ω :=
    filter_true_of_mem fun _ he => (mem_window.mp (mem_product.mp (hc' he)).1).2
  rw [Slices.possible,eq]
  rintro ⟨a,i⟩ ⟨b,j⟩ (ha : a.val = L+K) (hb : b.val = L+K)
  have hab : b = a := Fin.ext (hb.trans ha.symm)
  subst b
  let R := links (ends P) ω
  suffices links P.ends (univ.filter fun e => 0 < P.exchange e) ≤
      R.comap (fun x => (a,x)) from this (hc i j)
  refine links_le.mpr fun e he => ?_
  obtain ⟨t,ht,he⟩ := horizontal h (mem_filter.mp he).2
  have he' := links_le.mp (le_refl R) _ he
  obtain ⟨ha',hb'⟩ := mem_window.mp ht
  have hv (x : J) : R (t.succ,x) (a,x) :=
    climb h x (ha'.trans (Nat.le_succ _)) ha.le (by rw [ha];exact hb')
  exact R.trans' (R.symm' (hv _)) (R.trans' he' (hv _))

end Quench.FK.Network.Slab
end
