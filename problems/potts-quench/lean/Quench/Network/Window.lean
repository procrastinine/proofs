module

public import Quench.Network.Mesh

/-!
# Disjoint sets of time steps and their edge columns
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Slab

open scoped Classical
open Potts Matrix Filter Topology

variable {J E C : Type*} {n L K m r : ℕ} {d : ℝ}

def window (n L K : ℕ) := (univ : Finset (Fin n)).filter fun t =>
  L ≤ t.val ∧ t.val < L + K

@[simp] theorem mem_window {t : Fin n} :
    t ∈ window n L K ↔ L ≤ t.val ∧ t.val < L + K := by simp [window]

theorem window_size (h : L + K ≤ n) : (window n L K).card = K := by
  refine Eq.trans ?_ (card_range K)
  refine card_bij (fun t _ => t.val - L) ?_ ?_ ?_
  · intro t ht
    obtain ⟨h₁,h₂⟩ := mem_window.mp ht
    rw [mem_range]; omega
  · intro t ht u hu he
    obtain ⟨h₁,h₂⟩ := mem_window.mp ht
    obtain ⟨h₃,h₄⟩ := mem_window.mp hu
    exact Fin.ext (by omega)
  intro t ht
  rw [mem_range] at ht
  exact ⟨⟨L+t,by omega⟩,mem_window.mpr (by simp; omega),by simp⟩

variable [Fintype J] [Fintype E]

def slab (n L K : ℕ) : Finset (Edge n J E) := window n L K ×ˢ univ

def bundle (n L K : ℕ) (u : J ⊕ E) : Finset (Edge n J E) :=
  window n L K ×ˢ {u}

theorem bundle_sub (u : J ⊕ E) : bundle n L K u ⊆ slab n L K :=
  product_subset_product le_rfl (subset_univ _)

omit [Fintype J] [Fintype E] in
theorem bundle_disjoint {u v : J ⊕ E} (h : u ≠ v) :
    Disjoint (bundle n L K u) (bundle n L K v) := by
  refine disjoint_left.mpr fun p hp hq => h ?_
  exact (mem_singleton.mp (mem_product.mp hp).2).symm.trans
    (mem_singleton.mp (mem_product.mp hq).2)

theorem slab_sep {i j : ℕ} (h : i < j) :
    Disjoint (slab (J := J) (E := E) n (i*K) K) (slab n (j*K) K) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have ha := (mem_window.mp (mem_product.mp hp).1).2
  have hb := (mem_window.mp (mem_product.mp hq).1).1
  have hx := Nat.mul_le_mul_right K h
  rw [Nat.succ_mul] at hx
  exact (not_lt_of_ge (hx.trans hb)) ha

theorem slabs_disjoint {i j : ℕ} (h : i ≠ j) :
    Disjoint (slab (J := J) (E := E) n (i*K) K) (slab n (j*K) K) := by
  rcases lt_or_gt_of_ne h with hh|hh
  · exact slab_sep hh
  exact (slab_sep hh).symm

def interfaces (m K : ℕ) := (range m).image fun i => i*K+K

omit [Fintype J] [Fintype E] in
theorem end_across (P : Network J E) (C : Type*) [Fintype C] [Nonempty C]
    (hd : 0 < d) (hk : 0 < K) (x y : J) :
    (cuts P C hd (m*K)).Across (interfaces m K) (left _ x) (right _ y) := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  change 0 < i*K+K ∧ i*K+K ≤ m*K
  rw [← Nat.succ_mul]
  exact ⟨by positivity,Nat.mul_le_mul_right K (mem_range.mp hi)⟩

end Quench.FK.Network.Slab
end
