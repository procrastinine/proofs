module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.Convex

/-!
# Holomorphic primitives on rectangular domains

For each pair of points use the horizontal segment followed by the
vertical one. The integral around a rectangle vanishes, so these
two-segment integrals add. Their local derivative is the familiar
one on a small disk.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open Set Metric MeasureTheory

structure Rectangular (U : Set ℂ) : Prop where
  opens : IsOpen U
  convex : Convex ℝ U
  mix : ∀ z ∈ U, ∀ w ∈ U, (z.re : ℂ)+w.im*I ∈ U

namespace Rectangular

variable {U : Set ℂ} {a b c t : ℂ} {f : ℂ → ℂ}

theorem interval {u v : Set ℝ} (hu : IsOpen u) (hv : IsOpen v)
    (h₁ : Convex ℝ u) (h₂ : Convex ℝ v) : Rectangular {z : ℂ | z.re ∈ u ∧ z.im ∈ v} := by
  refine ⟨(hu.preimage continuous_re).inter (hv.preimage continuous_im),
    (h₁.linear_preimage reCLM.toLinearMap).inter (h₂.linear_preimage imCLM.toLinearMap),?_⟩
  exact fun z hz w hw => by simp [hz.1,hw.2]

theorem subset (h : Rectangular U) (ha : a ∈ U) (hb : b ∈ U) :
    Rectangle a b ⊆ U :=
  h.convex.rectangle_subset ha hb (h.mix _ ha _ hb) (h.mix _ hb _ ha)

def hor (f : ℂ → ℂ) (a b t : ℂ) :=
  ∫ x : ℝ in a.re..b.re, f (x+t.im*I)

def vert (f : ℂ → ℂ) (a b t : ℂ) :=
  I • ∫ y : ℝ in a.im..b.im, f (t.re+y*I)

theorem hor_integrable (h : Rectangular U) (hf : ContinuousOn f U)
    (ha : a ∈ U) (hb : b ∈ U) (ht : t ∈ U) :
    IntervalIntegrable (fun x : ℝ => f (x+t.im*I)) volume a.re b.re := by
  refine (hf.comp (f := fun x : ℝ => x+t.im*I) (by fun_prop) ?_).intervalIntegrable
  intro x hx
  have hh := h.subset (h.mix _ ha _ ht) (h.mix _ hb _ ht)
  apply hh
  simp [Rectangle,mem_reProdIm,hx]

theorem vert_integrable (h : Rectangular U) (hf : ContinuousOn f U)
    (ha : a ∈ U) (hb : b ∈ U) (ht : t ∈ U) :
    IntervalIntegrable (fun y : ℝ => f (t.re+y*I)) volume a.im b.im := by
  refine (hf.comp (f := fun y : ℝ => t.re+y*I) (by fun_prop) ?_).intervalIntegrable
  intro y hy
  have hh := h.subset (h.mix _ ht _ ha) (h.mix _ ht _ hb)
  apply hh
  simp [Rectangle,mem_reProdIm,hy]

theorem wedge_add (h : Rectangular U) (hf : DifferentiableOn ℂ f U)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) :
    wedgeIntegral a b f + wedgeIntegral b c f = wedgeIntegral a c f := by
  have hh : hor f a b a + hor f b c a = hor f a c a :=
    intervalIntegral.integral_add_adjacent_intervals
      (h.hor_integrable hf.continuousOn ha hb ha) (h.hor_integrable hf.continuousOn hb hc ha)
  have hv : vert f a b c + vert f b c c = vert f a c c := by
    rw [vert,vert,vert, ← smul_add, intervalIntegral.integral_add_adjacent_intervals
      (h.vert_integrable hf.continuousOn ha hb hc) (h.vert_integrable hf.continuousOn hb hc hc)]
  have he : hor f b c a - hor f b c b + vert f a b c - vert f a b b = 0 := by
    have hm := hf.isConservativeOn _ _ (h.subset (h.mix _ hb _ ha) (h.mix _ hc _ hb))
    rw [← add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq] at hm
    simpa [hor,vert] using hm
  change (hor f a b a + vert f a b b) + (hor f b c b + vert f b c c) =
    hor f a c a + vert f a c c
  rw [← hh, ← hv]
  linear_combination -he

theorem wedge_deriv (h : Rectangular U) (hf : DifferentiableOn ℂ f U)
    (ha : a ∈ U) (ht : t ∈ U) :
    HasDerivAt (fun z => wedgeIntegral a z f) (f t) t := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp h.opens t ht
  have hd := (hf.mono hs).isConservativeOn.hasDerivAt_wedgeIntegral
    (hf.continuousOn.mono hs) (mem_ball_self hr)
  refine (hd.const_add (wedgeIntegral a t f)).congr_of_eventuallyEq ?_
  filter_upwards [h.opens.mem_nhds ht] with z hz
  exact (h.wedge_add hf ha ht hz).symm

theorem exact (h : Rectangular U) (hf : DifferentiableOn ℂ f U) :
    IsExactOn f U := by
  by_cases he : U.Nonempty
  · obtain ⟨a,ha⟩ := he
    exact ⟨_,fun _ => h.wedge_deriv hf ha⟩
  exact ⟨0,fun _ hx => (he ⟨_,hx⟩).elim⟩

end Rectangular

end Quench.Potts.Contour
end
