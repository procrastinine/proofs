module

public import Quench.Potts.Analytic.SineSamples

/-!
# Cubic accuracy of interpolation from a fourth-order translation error
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Interpolation

open Real Set
open scoped ComplexConjugate

variable {a B T : ℝ} {z s : ℂ}

/-- The data used by the contour argument. The size of a level is
measured by the reciprocal of the exponential of the rectangle height. -/
structure Bounds (f : ℂ → ℂ) (a T M : ℝ) : Prop where
  coef : 0 ≤ M
  shift : |a| ≤ 1/8
  height : 1 ≤ T
  analytic : AnalyticOnNhd ℂ f (slab a T)
  first : ‖f u‖ ≤ M / exp (π*T)
  second : ‖f v‖ ≤ M / exp (π*T)
  end_le : ∀ s ∈ slab a T, |s.im| = T → ‖f s‖ ≤ M
  side_le : ∀ s ∈ slab a T, s.re = a →
    ‖f s + f (s+1)‖ ≤ M / exp (π*T)^4 * exp (π*|s.im|)^4

namespace Bounds

variable {f : ℂ → ℂ} {M : ℝ} (H : Bounds f a T M)
include H

theorem sample_le (s : ℂ) :
    ‖sample (f u) (f v) s‖ ≤ exp (π*|s.im|) * (2*M/exp (π*T)) := by
  refine (sample_norm _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  exact (add_le_add H.first H.second).trans_eq (by ring)

theorem end_error (hs : s ∈ slab a T) (hy : |s.im| = T) : ‖residual f s‖ ≤ 3*M := by
  have hh := H.sample_le s
  rw [hy,mul_div_cancel₀ _ (exp_pos _).ne'] at hh
  exact (norm_sub_le _ _).trans (by linarith [H.end_le s hs hy])

theorem inv (hs : Edge a T s) :
    ‖(stripSin (s-u))⁻¹‖ ≤ 10/exp (π*|s.im|) ∧
    ‖(stripSin (s-v))⁻¹‖ ≤ 10/exp (π*|s.im|) := by
  constructor
  · simpa using (core_u H.shift H.height).inv_le hs
  · simpa using (core_v H.shift H.height).inv_le hs

theorem end_quotient (hs : s ∈ slab a T) (hy : |s.im| = T) :
    ‖quotient f s‖ ≤ 300*M / exp (π*T)^2 := by
  have he : Edge a T s := ⟨hs,.inr (.inr hy)⟩
  obtain ⟨hu,hv⟩ := H.inv he
  rw [hy] at hu hv
  rw [quotient_value H.shift H.height he,norm_mul,norm_mul]
  have hm := H.coef
  refine (mul_le_mul (mul_le_mul (H.end_error hs hy) hu (norm_nonneg _) (by positivity)) hv
    (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem side_quotient (hs : s ∈ slab a T) (ha : s.re = a) :
    ‖quotient f s + quotient f (s+1)‖ ≤
      (100*M / exp (π*T)^4) * exp (π*|s.im|)^2 := by
  obtain ⟨hu,hv⟩ := H.inv ⟨hs,.inl ha⟩
  rw [quotient_add H.shift H.height hs ha,norm_mul,norm_mul]
  have hm := H.coef
  refine (mul_le_mul (mul_le_mul (H.side_le s hs ha) hu (norm_nonneg _) (by positivity)) hv
    (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem interior (hz : Core a T B z) :
    ‖quotient f z‖ ≤ 8000*M * exp (π*B) / exp (π*T)^3 := by
  have hm := H.coef
  refine (sine_mean hz (V := 100*M / exp (π*T)^4) (by positivity)
    (quotient_analytic H.analytic H.shift H.height)
    (fun _ hs hy => H.end_quotient hs hy) (fun _ hs ha => H.side_quotient hs ha)).trans_eq ?_
  field_simp
  ring

theorem interpolate (hz : Core a T B z) :
    ‖f z - sample (f u) (f v) z‖ ≤ 8000*M * exp (π*B)^3 / exp (π*T)^3 := by
  have hu : ‖stripSin (z-u)‖ ≤ exp (π*B) :=
    (stripSin_norm _).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by simpa [u] using hz.level) pi_pos.le))
  have hv : ‖stripSin (z-v)‖ ≤ exp (π*B) :=
    (stripSin_norm _).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by simpa [v] using hz.level) pi_pos.le))
  change ‖residual f z‖ ≤ _
  rw [residual_recover H.shift H.height hz.mem,norm_mul,norm_mul]
  have hm := H.coef
  refine (mul_le_mul (mul_le_mul (H.interior hz) hv (norm_nonneg _) (by positivity)) hu
    (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end Bounds

end Quench.Potts.Interpolation
end
