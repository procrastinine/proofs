import Kpz.ModeExclusion.BlockKernel
import Kpz.Profile.WaveProjection

/-!
# Cosine transform of the separation of two spin blocks

Reflection makes the sine part of the structure factor vanish.
Consequently displacing the triangular weight in space multiplies
the Fourier response by a cosine.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Real MeasureTheory Kpz.Profile Kpz.Transport Kpz.Profile.UniformColour
open Kpz.Profile.UniformColour.Certificate Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

private lemma sine_zero {c : ℤ → ℝ} (he : ∀ y, c (-y) = c y) (k : ℝ) :
    ∑' y : ℤ, sin (k*y) * c y = 0 := by
  have h := (Equiv.neg ℤ).tsum_eq (fun y => sin (k*y) * c y)
  simp only [Equiv.neg_apply,Int.cast_neg,he,mul_neg,sin_neg,neg_mul,tsum_neg] at h
  linarith

lemma shift_cos {c : ℤ → ℝ} (hc : Summable c) (he : ∀ y, c (-y) = c y) (k : ℝ) (z : ℤ) :
    ∑' y : ℤ, cos (k*y) * c (y+z) = cos (k*z) * ∑' y : ℤ, cos (k*y) * c y := by
  have hs (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) :
      Summable fun y : ℤ => f (k*y) * c y := by
    refine Summable.of_norm <| hc.norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf _)
  have hc' := (hs cos abs_cos_le_one).mul_left (cos (k*z))
  have hs' := (hs sin abs_sin_le_one).mul_left (sin (k*z))
  rw [← (Equiv.addRight (-z)).tsum_eq (fun y : ℤ => cos (k*y) * c (y+z))]
  trans ∑' y : ℤ, (cos (k*z) * (cos (k*y) * c y) + sin (k*z) * (sin (k*y) * c y))
  · apply tsum_congr
    intro y
    simp only [Equiv.coe_addRight,Int.cast_sub,
      ← sub_eq_add_neg,mul_sub,cos_sub]
    ring
  · rw [hc'.tsum_add hs',tsum_mul_left,tsum_mul_left,sine_zero he,mul_zero,add_zero]

lemma weighted_shift {c : ℤ → ℝ} (hc : Summable c) (he : ∀ y, c (-y) = c y)
    (N : ℝ) (z : ℤ) :
    (∑' y : ℤ, Clock.tent 1 (y/N^2) * c (y+z)) =
      cosineIncrement (fun p => cos (z/N^2*p) * ∑' y : ℤ, cos (p/N^2*y)*c y) 1 := by
  have hs : Summable (fun y => c (y+z)) := hc.comp_injective (add_left_injective z)
  rw [← cosine_series hs]
  congr 1
  ext p
  rw [shift_cos hc he,show p/N^2*z = z/N^2*p by ring]

end Kpz.ModeExclusion.Microscopic
