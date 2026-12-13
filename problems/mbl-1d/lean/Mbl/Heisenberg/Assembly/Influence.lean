module

public import Mbl.Heisenberg.Assembly.Middle

/-!
# Which cells can contribute to a change of gap

A core contributes only if a spin in its support changes. Away from
the candidate pivot, we sum a uniform variation bound over those cells.
If the pivot is a middle spin, only its smaller control coefficient
needs to be charged.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} (w : Windows b) (σ : w.Choice) (s t : Config b.volume)

def touched (k : ℤ) : Prop := ∃ i : ↥b.volume, i.val ∈ w.support σ k ∧ s i ≠ t i

lemma touched_inside {j k l : ℤ} (hl : l ∈ b.cells)
    (hst : ∀ i : ↥b.volume, s i ≠ t i → i.val ∈ b.span j k)
    (ht : w.touched σ s t l) : j ≤ l ∧ l ≤ k+1 := by
  obtain ⟨i,hi,hd⟩ := ht
  obtain ⟨_,h₁,h₂⟩ := b.mem_span.mp (hst i hd)
  obtain ⟨_,h₃,h₄⟩ := b.mem_span.mp (w.support_span σ hl hi)
  omega

lemma touched_support {j k l : ℤ} (hl : l ∈ b.cells)
    (hst : ∀ i : ↥b.volume, s i ≠ t i → i.val ∈ b.span j k)
    (ht : w.touched σ s t l) : w.support σ l ⊆ b.span (j-2*R) (k+2*R) := by
  have hr := w.touched_inside σ s t hl hst ht
  intro z hz
  obtain ⟨hv,ha,hb⟩ := b.mem_span.mp (w.support_span σ hl hz)
  exact b.mem_span.mpr ⟨hv,by unfold R; omega,by unfold R; omega⟩

variable {w σ s t} {k : ℤ}

lemma restrict_eq {I : Finset ℤ} (h : I ⊆ b.volume)
    (ha : ∀ i : ↥b.volume, i.val ∈ I → s i = t i) :
    restrictConfig h s = restrictConfig h t := by
  funext j
  exact ha (siteInclusion h j) j.property

lemma restrict_diff {I : Finset ℤ} (h : I ⊆ b.volume)
    (i : ↥b.volume) (hi : i.val ∈ I) (hd : s i ≠ t i) :
    restrictConfig h s ≠ restrictConfig h t :=
  fun he => hd (congrFun he ⟨i,hi⟩)

namespace System

variable {u : ℝ} {r : ℕ} {mesh : Mesh u r} (D : w.System u mesh)
  (σ : w.Choice) (s t : Config b.volume) (x y : Sample)

def goodOnSupport (z : Sample) :=
  ∀ l ∈ b.cells, w.touched σ s t l → D.good σ l z

def coreResponse (k : ℤ) (hk : k ∈ b.cells) :=
  (D.coreEnergy k hk (σ (k-1)) (σ k) x s - D.coreEnergy k hk (σ (k-1)) (σ k) x t) -
  (D.coreEnergy k hk (σ (k-1)) (σ k) y s - D.coreEnergy k hk (σ (k-1)) (σ k) y t)

def change (k : ℤ) :=
  (D.E σ k x s - D.E σ k x t) - (D.E σ k y s - D.E σ k y t)

lemma change_sum :
    D.gap σ x s t - D.gap σ y s t = ∑ k ∈ b.cells, D.change σ s t x y k := by
  simp only [gap,System.diagonal,change,sum_sub_distrib]

lemma change_eq (hk : k ∈ b.cells) :
    D.change σ s t x y k =
      D.coreResponse σ s t x y k hk + w.middleResponse σ s t x y k := by
  rw [← w.middle_response σ s t x y k hk]
  simp only [change,E,dite_eq_left hk,coreResponse]
  ring

lemma untouched_zero (hk : k ∈ b.cells) (h : ¬ w.touched σ s t k) :
    D.change σ s t x y k = 0 := by
  have he (i : ↥b.volume) (hi : i.val ∈ w.support σ k) : s i = t i := by
    by_contra hne
    exact h ⟨i,hi,hne⟩
  have hc (i : ↥b.volume) (hi : i.val ∈ w.control σ k) := he i (mem_union_right _ hi)
  have h₁ := restrict_eq (w.controls_volume k hk (σ (k-1)) (σ k)) hc
  have h₂ := restrict_eq (w.core_volume k hk (σ (k-1)) (σ k))
    (fun i hi => he i (mem_union_left _ hi))
  rw [D.change_eq σ s t x y hk,w.middle_zero σ s t x y k hk hc]
  unfold coreResponse coreEnergy
  rw [h₁,h₂,sub_self,sub_self,sub_self,add_zero]

lemma core_charge (hk : k ∈ b.cells) (hx : D.good σ k x) (hy : D.good σ k y)
    (hs : mesh.same b.volume x y) {S T : Finset ℤ}
    (hi : w.interior σ k ⊆ S) (hc : w.control σ k ⊆ S ∪ T) :
    |D.coreResponse σ s t x y k hk| + localVariation b S x y k ≤ charge b u S T x y k := by
  have hloc := w.support_span σ hk
  have hI : variation (w.interior σ k) x y ≤ localVariation b S x y k :=
    variation_mono _ _ (subset_inter hi (subset_union_left.trans hloc))
  have hC : variation (w.control σ k) x y ≤
      localVariation b S x y k + localVariation b T x y k := by
    refine (variation_mono x y ?_).trans
      (variation_union (S ∩ b.span (k-1) k) (T ∩ b.span (k-1) k) x y)
    intro z hz
    have hz' := hloc (mem_union_right _ hz)
    exact mem_union.mpr ((mem_union.mp (hc hz)).imp
      (fun h => mem_inter.mpr ⟨h,hz'⟩) (fun h => mem_inter.mpr ⟨h,hz'⟩))
  have hs' := localVariation_nonneg b S x y k
  have hu := D.pos
  have hb := gap_estimate (D.core_bound hk σ hx hy hs s) (D.core_bound hk σ hx hy hs t)
  change |D.coreResponse σ s t x y k hk| ≤
    2*(u^4*variation (w.interior σ k) x y + (u^4)⁻¹*variation (w.control σ k) x y) at hb
  have he := hb.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hI (by positivity))
    (mul_le_mul_of_nonneg_left hC (by positivity))) (by norm_num))
  unfold charge
  linarith only [he,mul_le_mul_of_nonneg_right D.inv_four_le hs',
    le_mul_of_one_le_left hs' D.four_le]

lemma charge_bound (hk : k ∈ b.cells) (hx : D.good σ k x) (hy : D.good σ k y)
    (hs : mesh.same b.volume x y) {S T : Finset ℤ}
    (hi : w.interior σ k ⊆ S) (hc : w.control σ k ⊆ S ∪ T)
    (hm : w.middle k (σ k) ⊆ S) :
    |D.change σ s t x y k| ≤ charge b u S T x y k := by
  have hsub : w.middle k (σ k) ⊆ w.support σ k :=
    (w.middle_controls k _ _).trans subset_union_right
  rw [D.change_eq σ s t x y hk]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl ?_).trans
    (D.core_charge σ s t x y hk hx hy hs hi hc))
  exact (w.middle_bound σ s t x y k).trans
    (variation_mono _ _ (subset_inter hm (hsub.trans (w.support_span σ hk))))

end System

end Mbl.Heisenberg.Rotation.Windows
