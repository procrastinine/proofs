module

public import Mbl.Heisenberg.Assembly.Sum

/-!
# Separation by a core field or a middle field

A change of an active field can only influence its own core. A changed
middle spin has a bare variation of unit slope, while the two adjacent
cores depend weakly on that field. These give the two ways to pass a
local separation estimate to the full gap.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows.System

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}
  (D : w.System u mesh)

variable (σ : w.Choice) (s t : Config b.volume) (x y : Sample)
  {l : ℤ} {A : Finset ℤ}

lemma core_separates (hl : l ∈ b.cells) (ht : w.touched σ s t l)
    (hc : ∀ i : ↥b.volume, i.val ∈ w.control σ l → s i = t i)
    (hA : ∀ k ∈ b.cells, w.touched σ s t k → w.support σ k ⊆ A)
    (hx : D.goodOnSupport σ s t x) (hy : D.goodOnSupport σ s t y) (hs : mesh.same b.volume x y)
    {p : ℤ} (hp : p ∈ w.interior σ l)
    (h : (u^(2*corePower r))⁻¹ * |x p-y p| ≤ |D.coreResponse σ s t x y l hl| +
      u^4 * variation ((w.support σ l).erase p) x y) :
    Real.exp (-D.K) * |x p-y p| ≤ |D.gap σ x s t - D.gap σ y s t| +
      Real.exp D.K * variation (A.erase p) x y := by
  apply D.from_core
  apply D.total_cost σ s t x y hl
  · rw [D.change_eq σ s t x y hl,w.middle_zero σ s t x y l hl hc,add_zero]
    refine h.trans (le_add_of_le_of_nonneg (add_le_add le_rfl ?_) (charge_nonneg _ _ _ _ _ _ _))
    exact mul_le_mul_of_nonneg_left (variation_mono _ _ (erase_subset_erase _ (hA l hl ht)))
      (by positivity)
  intro k hk hne hk'
  have hsub : w.support σ k ⊆ A.erase p := by
    intro z hz
    have hz' : z ≠ p := by
      intro he
      subst z
      exact disjoint_left.mp (w.cross σ hl hk hne.symm) hp hz
    exact mem_erase.mpr ⟨hz',hA k hk hk' hz⟩
  have hctrl := subset_union_right.trans hsub
  refine D.charge_bound σ s t x y hk (hx _ hk hk') (hy _ hk hk') hs
    (subset_union_left.trans hsub) (hctrl.trans subset_union_left) ?_
  exact (w.middle_controls k _ _).trans hctrl

lemma middle_separates (hl : l ∈ b.cells) (i : ↥b.volume)
    (hi : i.val ∈ w.middle l (σ l)) (hd : s i ≠ t i)
    (hA : ∀ k ∈ b.cells, w.touched σ s t k → w.support σ k ⊆ A)
    (hx : D.goodOnSupport σ s t x) (hy : D.goodOnSupport σ s t y) (hs : mesh.same b.volume x y) :
    Real.exp (-D.K) * |x i-y i| ≤ |D.gap σ x s t - D.gap σ y s t| +
      Real.exp D.K * variation (A.erase i.val) x y := by
  have hms (k : ℤ) : w.middle k (σ k) ⊆ w.support σ k :=
    (w.middle_controls k _ _).trans subset_union_right
  have ht : w.touched σ s t l := ⟨i,hms l hi,hd⟩
  have hist (k : ℤ) (hk : k ∈ b.cells) (h : w.touched σ s t k) :
      w.interior σ k ⊆ A.erase i.val := by
    intro z hz
    have hz' : z ≠ i.val := by
      intro he
      subst z
      exact disjoint_left.mp (w.middle_disjoint σ hk hl) hz hi
    exact mem_erase.mpr ⟨hz',hA k hk h (mem_union_left _ hz)⟩
  have hctrl (k : ℤ) (hk : k ∈ b.cells) (h : w.touched σ s t k) :
      w.control σ k ⊆ A.erase i.val ∪ {i.val} := by
    intro z hz
    by_cases hne : z = i.val
    · exact mem_union_right _ (mem_singleton.mpr hne)
    · exact mem_union_left _ (mem_erase.mpr ⟨hne,hA k hk h (mem_union_right _ hz)⟩)
  apply D.from_middle
  apply D.total_cost σ s t x y hl
  · have hm := w.middle_lower σ s t x y l i hi hd
    have hc := D.core_charge σ s t x y hl (hx l hl ht) (hy l hl ht) hs
      (hist l hl ht) (hctrl l hl ht)
    have he := D.change_eq σ s t x y hl
    have hp := gap_part (a := w.middleResponse σ s t x y l)
      (b := D.coreResponse σ s t x y l hl) (he.trans (add_comm _ _))
    have hv : variation ((w.middle l (σ l)).erase i.val) x y ≤
        localVariation b (A.erase i.val) x y l := by
      exact variation_mono _ _ (subset_inter
        (erase_subset_erase _ ((hms l).trans (hA l hl ht)))
        ((erase_subset _ _).trans ((hms l).trans (w.support_span σ hl))))
    have hn := mul_nonneg (by positivity : 0 ≤ u^4) (variation_nonneg (A.erase i.val) x y)
    linarith only [hm,hc,hp,hv,hn]
  intro k hk hne hk'
  refine D.charge_bound σ s t x y hk (hx _ hk hk') (hy _ hk hk') hs
    (hist k hk hk') (hctrl k hk hk') ?_
  intro z hz
  refine mem_erase.mpr ⟨?_,hA k hk hk' (hms k hz)⟩
  intro he
  subst z
  have h₁ := b.mem_span.mp (w.middle_span σ hl hi)
  have h₂ := b.mem_span.mp (w.middle_span σ hk hz)
  omega

end Mbl.Heisenberg.Rotation.Windows.System
