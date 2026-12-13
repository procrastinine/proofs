module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Holomorphic kernels on the rapidity strip

For a real orbit in a Hilbert space we use a kernel whose two arguments
continue independently to the strip. Compact subsets of the product are
then available for uniform Cauchy estimates.
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Profile.Cut

def strip : Set ℂ := {z | |z.im| < 1/2}

structure StripKernel (f : ℝ → ℝ → ℂ) where
  K : ℂ → ℂ → ℂ
  real : ∀ u v : ℝ, K u v = f u v
  left : ∀ z ∈ strip, DifferentiableOn ℂ (fun w => K w z) strip
  right : ∀ z ∈ strip, DifferentiableOn ℂ (K z) strip
  continuous : ContinuousOn (Function.uncurry K) (strip ×ˢ strip)

theorem strip_open : IsOpen strip :=
  isOpen_lt (continuous_im.abs) continuous_const

@[simp] theorem strip_real (x : ℝ) : (x : ℂ) ∈ strip := by
  simp only [strip, mem_ofPred_eq, ofReal_im, abs_zero]
  norm_num

theorem closedBall_subset_strip (c : ℝ) {R : ℝ} (hR : R < 1/2) :
    closedBall (c : ℂ) R ⊆ strip := by
  intro z hz
  have h := abs_im_le_norm (z - c)
  rw [sub_im, ofReal_im, sub_zero] at h
  exact lt_of_le_of_lt (h.trans (mem_closedBall_iff_norm.mp hz)) hR

end Kpz.Profile.Cut
