module

public import Mbl.Probability.Front.Patterns
public import Mathlib.Data.Int.Interval

/-!
# Geometry of admissible separating pairs

The eligible sites lie at distances from r through r plus
the integer part of r/10, on opposite sides of zero.
The trials use the whole annulus, with no restrictions imposed
on sites already tested at previous lengths.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Function

namespace Mbl.Probability.Front

section Pairs

variable {ι : Type*} [DecidableEq ι] {L R S : Finset ι}

def pairs (L R : Finset ι) : Finset (Finset ι) :=
  (L ×ˢ R).image fun p => {p.1,p.2}

theorem pairs_card (h : Disjoint L R) : (pairs L R).card = L.card * R.card := by
  rw [pairs, ← card_product, card_image_iff]
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨hu,hv⟩ := mem_product.mp hq
  change ({x,y} : Finset ι) = {u,v} at he
  have ha : x ∈ ({u,v} : Finset ι) := he ▸ mem_insert_self x {y}
  have hb : y ∈ ({u,v} : Finset ι) := he ▸ mem_insert_of_mem (mem_singleton_self y)
  simp only [mem_insert, mem_singleton] at ha hb
  exact Prod.ext (ha.resolve_right (fun e => disjoint_left.mp h hx (e.symm ▸ hv)))
    (hb.resolve_left (fun e => disjoint_left.mp h hu (e ▸ hy)))

theorem pairs_admissible (h : Disjoint L R) (hl : L ⊆ S) (hr : R ⊆ S) :
    ∀ t ∈ pairs L R, t ⊆ S ∧ t.card = 2 := by
  intro t ht
  obtain ⟨⟨l,r⟩,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  refine ⟨?_,card_pair (fun he => disjoint_left.mp h h₁ (he.symm ▸ h₂))⟩
  intro i hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with he|he
  · exact he.symm ▸ hl h₁
  · exact he.symm ▸ hr h₂

theorem successful_pair {Ω : Type*} {O D : ι → Set Ω} {ω : Ω}
    (hl : L ⊆ S) (hr : R ⊆ S) (h : ω ∈ realize O D S (pairs L R)) :
    ∃ l ∈ L, ∃ r ∈ R, ω ∈ D l ∧ ω ∈ D r ∧
      ∀ i ∈ S, i ≠ l → i ≠ r → ω ∈ O i := by
  obtain ⟨t,ht,hw⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨⟨l,r⟩,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact ⟨l,h₁,r,h₂,pattern_separating hw (hl h₁) (mem_insert_self _ _),
    pattern_separating hw (hr h₂) (mem_insert_of_mem (mem_singleton_self _)),
    fun i hi hn hn' => pattern_ordinary hw hi (by simp [hn,hn'])⟩

end Pairs

def box (r : ℕ) : Finset ℤ := Icc (-(2*r : ℤ)) (2*r)

def leftSites (r : ℕ) : Finset ℤ := Icc (-((r + r/10 : ℕ) : ℤ)) (-(r : ℤ))

def rightSites (r : ℕ) : Finset ℤ := Icc (r : ℤ) ((r + r/10 : ℕ) : ℤ)

def ringSites (r t : ℕ) := box r \ box t

def annulus (s : ℕ → ℕ) (m : ℕ) := ringSites (s m) (s (m-1))

lemma mem_box {r : ℕ} {i : ℤ} : i ∈ box r ↔ |i| ≤ 2*r := by
  rw [box, mem_Icc, abs_le]

lemma box_mono : Monotone box := by
  intro r t h i hi
  exact mem_box.mpr ((mem_box.mp hi).trans (by omega))

lemma box_card (r : ℕ) : (box r).card = 4*r + 1 := by
  rw [box, Int.card_Icc]
  omega

lemma ring_card {r : ℕ} (hr : 0 < r) (t : ℕ) : ((ringSites r t).card : ℝ) ≤ 5*r := by
  have hh := (card_le_card (sdiff_subset (s := box r) (t := box t))).trans_eq (box_card r)
  exact_mod_cast (show (ringSites r t).card ≤ 5*r from hh.trans (by omega))

lemma left_card (r : ℕ) : (leftSites r).card = r/10 + 1 := by
  rw [leftSites, Int.card_Icc]
  omega

lemma right_card (r : ℕ) : (rightSites r).card = r/10 + 1 := by
  rw [rightSites, Int.card_Icc]
  omega

lemma opposite_sites {r : ℕ} (hr : 0 < r) : Disjoint (leftSites r) (rightSites r) := by
  rw [disjoint_left]
  intro i hi hi'
  simp only [leftSites, rightSites, mem_Icc] at hi hi'
  omega

lemma left_in_ring {r t : ℕ} (h : 2*t < r) : leftSites r ⊆ ringSites r t := by
  intro i hi
  rw [leftSites, mem_Icc] at hi
  apply mem_sdiff.mpr
  simp only [box, mem_Icc]
  omega

lemma right_in_ring {r t : ℕ} (h : 2*t < r) : rightSites r ⊆ ringSites r t := by
  intro i hi
  rw [rightSites, mem_Icc] at hi
  apply mem_sdiff.mpr
  simp only [box, mem_Icc]
  omega

lemma pairs_many {r : ℕ} (hr : 0 < r) :
    (1/100 : ℝ) * (r : ℝ)^2 ≤ (pairs (leftSites r) (rightSites r)).card := by
  rw [pairs_card (opposite_sites hr), left_card, right_card, Nat.cast_mul]
  have hh : (r : ℝ) ≤ 10*((↑(r/10 + 1 : ℕ)) : ℝ) := by
    exact_mod_cast (show r ≤ 10*(r/10+1) by omega)
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg r) hh 2]

lemma annulus_pairwise {s : ℕ → ℕ} (hs : Monotone s) :
    Pairwise (Disjoint on (fun m => (annulus s m : Set ℤ))) := by
  have hlt {m n : ℕ} (hm : m < n) : Disjoint (annulus s m : Set ℤ) (annulus s n : Set ℤ) := by
    apply Set.disjoint_left.mpr
    intro i hi hi'
    exact (mem_sdiff.mp hi').2 (box_mono (hs (by omega : m ≤ n-1)) (mem_sdiff.mp hi).1)
  intro m n hne
  exact (lt_or_gt_of_ne hne).elim hlt (fun h => (hlt h).symm)

end Mbl.Probability.Front
