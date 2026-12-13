module

public import Mbl.Heisenberg.Assembly.System

/-!
# Intersections of cores and cuts

Nonadjacent cores have disjoint field windows. Two adjacent cores may
share control spins, but neither changes any spin in the other one's
support. An unrotated bond is disjoint from every cut interior.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} (w : Windows b) (σ : w.Choice)

abbrev interior (k : ℤ) := w.core k (σ (k-1)) (σ k)
abbrev control (k : ℤ) := w.controls k (σ (k-1)) (σ k)
abbrev support (k : ℤ) := w.interior σ k ∪ w.control σ k
abbrev free (k : ℤ) := w.untouched k (σ (k-1)) (σ k)
abbrev region (k : ℤ) := w.fields k (σ (k-1)) (σ k)

variable {k l z : ℤ} (hk : k ∈ b.cells) (hl : l ∈ b.cells)

include hk in
lemma support_span : w.support σ k ⊆ b.span (k-1) k :=
  (w.subset_fields k _ _).trans (w.fields_inside k hk _ _)

lemma support_left (h : 1 < k) (hz : z ∈ w.support σ k) :
    (w.cut (k-1) (σ (k-1))).a + w.m < z := by
  have hprev := w.previous_bound k (σ (k-1))
  have hcurr := w.cut_bounds k (σ k)
  simp only [support,interior,control,core,controls,leftEnd,ite_eq_left h,
    mem_Ioc,mem_union,Cut.mid,cut_width] at hz
  split at hz <;> simp at hz <;> omega

lemma support_right (h : k < b.n) (hz : z ∈ w.support σ k) :
    z ≤ (w.cut k (σ k)).a + 2*w.m := by
  have hprev := w.previous_bound k (σ (k-1))
  have hcurr := w.cut_bounds k (σ k)
  simp only [support,interior,control,core,controls,rightEnd,ite_eq_left h,
    mem_Ioc,mem_union,Cut.mid,cut_width] at hz
  split at hz <;> simp at hz <;> omega

include hk hl in
lemma cross (hne : k ≠ l) : Disjoint (w.interior σ k) (w.support σ l) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨_,h₁,h₂⟩ := b.mem_span.mp (w.core_inside k hk _ _ hx)
  obtain ⟨_,h₃,h₄⟩ := b.mem_span.mp (w.support_span σ hl hy)
  have hnk := b.mem_cells.mp hk
  have hnl := b.mem_cells.mp hl
  rcases lt_or_gt_of_ne hne with h | h
  · have he : l-1 = k := by omega
    have hb := w.support_left σ (by omega) hy
    rw [he] at hb
    rw [interior,core,mem_Ioc,rightEnd,ite_eq_left (show k < b.n by omega)] at hx
    omega
  · have he : k-1 = l := by omega
    have hb := w.support_right σ (by omega) hy
    rw [interior,core,mem_Ioc,leftEnd,ite_eq_left (show 1 < k by omega),he] at hx
    omega

include hk hl in
lemma middle_disjoint : Disjoint (w.interior σ k) (w.middle l (σ l)) := by
  by_cases he : k = l
  · subst l
    exact (w.disjoint k _ _).mono_right (w.middle_controls k _ _)
  · exact (w.cross σ hk hl he).mono_right ((w.middle_controls l _ _).trans subset_union_right)

include hk in
lemma middle_span : w.middle k (σ k) ⊆ b.span k k := by
  rw [middle]
  split
  · apply Finset.Subset.trans _ (w.cut_strip k hk (σ k))
    intro x hx
    simp only [Cut.mid,Cut.strip,mem_Ioc,mem_Icc,cut_width] at hx ⊢
    omega
  · exact empty_subset _

include hl in
lemma far_cut (h : l ≠ k) (h' : l ≠ k+1) :
    Disjoint (w.support σ l) (b.span k k) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨_,h₁,h₂⟩ := b.mem_span.mp (w.support_span σ hl hx)
  obtain ⟨_,h₃,h₄⟩ := b.mem_span.mp hy
  omega

include hk hl in
lemma cut_free (h : k < b.n) :
    Disjoint (w.cut k (σ k)).sites (w.free σ l) := by
  apply disjoint_left.mpr
  intro x hx hy
  have he := b.mem_span.mp (w.cut_strip k hk _ ((w.cut k (σ k)).sites_sub hx))
  have hs := b.mem_span.mp (w.core_inside l hl _ _ (w.untouched_sub l _ _ hy))
  simp only [free,untouched,mem_Icc] at hy
  simp only [Cut.sites,cut_width,mem_Ioc] at hx
  by_cases heq : l = k
  · subst l
    rw [ite_eq_left h] at hy
    omega
  have he' : l-1 = k := by omega
  rw [ite_eq_left (show 1 < l by have := b.mem_cells.mp hk; omega),he'] at hy
  omega

include hk in
lemma cut_boundary (j : Fin w.t) (hz : z ∈ (w.cut k j).sites) :
    b.x+1 < z ∧ z < b.right := by
  have hp : (w.cut k j).a ∈ (w.cut k j).strip := by
    simp only [Cut.strip,mem_Icc,cut_width]
    omega
  have hq : (w.cut k j).a+3*w.m+1 ∈ (w.cut k j).strip := by
    simp only [Cut.strip,mem_Icc,cut_width]
    omega
  have h₁ := b.mem_volume.mp (w.cut_volume _ hk j hp)
  have h₂ := b.mem_volume.mp (w.cut_volume _ hk j hq)
  simp only [Cut.sites,cut_width,mem_Ioc] at hz
  omega

include hk in
lemma support_left_boundary (h : k ≠ 1) (hz : z ∈ w.support σ k) :
    b.x+1 < z := by
  have hnk := b.mem_cells.mp hk
  have hp := w.support_left σ (by omega) hz
  have hleft := w.previous_bound k (σ (k-1))
  have hn : 0 ≤ (b.B:ℤ)*(k-1-1) := mul_nonneg (by positivity) (by omega)
  have := w.mpos
  omega

include hk in
lemma support_right_boundary (h : k ≠ b.n) (hz : z ∈ w.support σ k) :
    z < b.right := by
  have hnk := b.mem_cells.mp hk
  have hp := w.support_right σ (by omega) hz
  have hright := w.cut_bounds k (σ k)
  have hB := mul_le_mul_of_nonneg_left hnk.2 (show 0 ≤ (b.B:ℤ) by positivity)
  rw [Grid.right,Grid.length,Nat.cast_mul]
  omega

end Mbl.Heisenberg.Rotation.Windows
