module

public import Quench.Three.Contour.HarmonicBox
public import Quench.Three.Contour.Regular
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Choosing a rectangle of analyticity

A condition that holds in a neighborhood of each point of a closed
rectangle also holds on a slightly larger closed rectangle. Its
interior can therefore be used to factor the analytic functions.
-/

@[expose] public section
noncomputable section

open Filter Topology Complex Set Metric
namespace Quench.Potts.HarmonicBox

open Contour

variable {a b c d : ℝ}

theorem compact : IsCompact (box a b c d) :=
  isCompact_of_isClosed_isBounded closed bounded

theorem convex : Convex ℝ (box a b c d) := by
  have he : box a b c d = {z : ℂ | z.re ∈ Icc a b ∧ z.im ∈ Icc c d} := by
    ext
    simp [box,and_assoc]
  rw [he]
  exact ((convex_Icc a b).linear_preimage reCLM.toLinearMap).inter
    ((convex_Icc c d).linear_preimage imCLM.toLinearMap)

theorem near_interval (hab : a ≤ b) {x r : ℝ} (hr : 0 < r) (hx : a-r ≤ x) (hx' : x ≤ b+r) :
    ∃ y ∈ Icc a b, |x-y| ≤ r := by
  rcases lt_or_ge x a with h | h
  · exact ⟨a,⟨le_rfl,hab⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rcases lt_or_ge b x with h' | h'
  · exact ⟨b,⟨hab,le_rfl⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  exact ⟨x,⟨h,h'⟩,by simpa using hr.le⟩

theorem expand (hab : a ≤ b) (hcd : c ≤ d) {p : ℂ → Prop}
    (h : ∀ z ∈ box a b c d, ∀ᶠ w in 𝓝 z, p w) :
    ∃ U V : Set ℂ, Rectangular U ∧ IsCompact V ∧ IsPreconnected V ∧
      box a b c d ⊆ U ∧ U ⊆ V ∧ ∀ w ∈ V, p w := by
  have hs : box a b c d ⊆ interior {w | p w} :=
    fun z hz => mem_interior_iff_mem_nhds.mpr (h z hz)
  obtain ⟨δ,hδ,h₀⟩ := compact.exists_thickening_subset_open isOpen_interior hs
  let r := δ/3
  have hr : 0 < r := by unfold r; positivity
  refine ⟨_,box (a-r) (b+r) (c-r) (d+r),
    Rectangular.interval isOpen_Ioo isOpen_Ioo (convex_Ioo (a-r) (b+r)) (convex_Ioo (c-r) (d+r)),
    compact,convex.isPreconnected,?_,?_,?_⟩
  · rintro z ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro z ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨x,hx,hx'⟩ := near_interval hab hr h₁ h₂
  obtain ⟨y,hy,hy'⟩ := near_interval hcd hr h₃ h₄
  refine interior_subset (h₀ (mem_thickening_iff.mpr ⟨x+y*I,?_,?_⟩))
  · simp [box,hx.1,hx.2,hy.1,hy.2]
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (norm_le_abs_re_add_abs_im _)
  simp
  unfold r at hx' hy'
  linarith

end Quench.Potts.HarmonicBox
end
