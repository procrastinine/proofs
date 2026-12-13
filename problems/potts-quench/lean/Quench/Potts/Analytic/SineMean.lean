module

public import Quench.Potts.Analytic.SineDivision

/-!
# An interior bound for an almost antiperiodic function
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Interpolation

open Real Set
open scoped ComplexConjugate

variable {a B T : ℝ} {z s : ℂ}

variable {f : ℂ → ℂ} {H V : ℝ}

def integrand (f : ℂ → ℂ) (z : ℂ) :=
  divide (fun u => f u - f z * stripCos (u-z)) z

theorem integrand_analytic (hf : AnalyticOnNhd ℂ f (slab a T)) (hz : Core a T B z) :
    AnalyticOnNhd ℂ (integrand f z) (slab a T) :=
  divide_analytic (fun u hu => (hf u hu).sub (analyticAt_const.mul
    (cosine_analytic z u))) hz

theorem integrand_value (hs : stripSin (s-z) ≠ 0) :
    integrand f z s = (f s - f z * stripCos (s-z)) / stripSin (s-z) :=
  divide_value (by simp) hs

theorem integrand_difference (hs : stripSin (s-z) ≠ 0) :
    integrand f z s - integrand f z (s+1) = (f s + f (s+1)) * (stripSin (s-z))⁻¹ := by
  have he : stripSin (s+1-z) ≠ 0 := by
    rw [show s+1-z = s-z+1 by ring,sin_add]
    exact neg_ne_zero.mpr hs
  rw [integrand_value hs,integrand_value he,show s+1-z = s-z+1 by ring,cos_add,sin_add]
  field_simp
  ring

theorem integrand_side (hz : Core a T B z) (hs : s ∈ slab a T) (ha : s.re = a)
    (hv : ‖f s + f (s+1)‖ ≤ V * exp (π*|s.im|)^2) :
    ‖integrand f z s - integrand f z (s+1)‖ ≤ V * (10*exp (π*B)) * exp (π*|s.im|) := by
  have he : Edge a T s := ⟨hs,.inl ha⟩
  rw [integrand_difference (hz.ne he),norm_mul]
  refine (mul_le_mul hv (hz.inv_le he) (norm_nonneg _) ((norm_nonneg _).trans hv)).trans_eq ?_
  field_simp

theorem integrand_end {b : ℂ} (hz : Core a T B z) (hs : s ∈ slab a T) (hy : |s.im| = T)
    (hu : ‖stripCos (s-z) + stripSin (s-z) * b‖ = exp (-(π*|(s-z).im|)))
    (hh : ‖f s‖ ≤ H) :
    ‖integrand f z s - f z * b‖ ≤ H * (10*exp (π*B) / exp (π*T)) + ‖f z‖/2 := by
  have he : Edge a T s := ⟨hs,.inr (.inr hy)⟩
  have hn := hz.ne he
  have hm : ‖(stripCos (s-z) + stripSin (s-z) * b) / stripSin (s-z)‖ ≤ 1/2 := by
    rw [norm_div,hu,div_le_iff₀ (norm_pos_iff.mpr hn)]
    exact hz.cot_error hy
  have hd : integrand f z s - f z * b =
      f s * (stripSin (s-z))⁻¹ -
        f z * ((stripCos (s-z) + stripSin (s-z) * b) / stripSin (s-z)) := by
    rw [integrand_value hn]
    field_simp
    ring
  rw [hd]
  refine (norm_sub_le _ _).trans ?_
  have hv := hz.inv_le he
  rw [hy] at hv
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul hh hv (norm_nonneg _) ((norm_nonneg _).trans hh))
    ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_eq (by ring))

/-- Interior control from the two horizontal bounds and the error under
translation by one. The error may grow quadratically in the exponential
coordinate, since the contour supplies one inverse power. -/
theorem sine_mean (hz : Core a T B z) (hv : 0 ≤ V)
    (hf : AnalyticOnNhd ℂ f (slab a T))
    (hh : ∀ s ∈ slab a T, |s.im| = T → ‖f s‖ ≤ H)
    (hs : ∀ s ∈ slab a T, s.re = a → ‖f s + f (s+1)‖ ≤ V * exp (π*|s.im|)^2) :
    ‖f z‖ ≤ 2 * (H * (10*exp (π*B) / exp (π*T)) + V * (10*exp (π*B)) * exp (π*T)) := by
  have ht := hz.T_nonneg
  have hi := hz.level
  have hd := hz.height
  have hc := contour_norm (w := f z * Complex.I)
    (H := H * (10*exp (π*B) / exp (π*T)) + ‖f z‖/2)
    (V := V*(10*exp (π*B))) ht (by positivity) (integrand_analytic hf hz)
  have hl : ∀ s ∈ slab a T, s.im = -T →
      ‖integrand f z s - -(f z * Complex.I)‖ ≤ H*(10*exp (π*B)/exp (π*T)) + ‖f z‖/2 := by
    intro s hx hy
    have he : |s.im| = T := by rw [hy,abs_neg,abs_of_nonneg ht]
    rw [← mul_neg]
    apply integrand_end hz hx he _ (hh s hx he)
    rw [mul_neg,← sub_eq_add_neg,lower,abs_of_nonpos (show (s-z).im ≤ 0 by
      rw [Complex.sub_im];linarith [neg_le_abs z.im]),mul_neg,neg_neg]
  have hu : ∀ s ∈ slab a T, s.im = T →
      ‖integrand f z s - f z * Complex.I‖ ≤ H*(10*exp (π*B)/exp (π*T)) + ‖f z‖/2 := by
    intro s hx hy
    have he : |s.im| = T := by rw [hy,abs_of_nonneg ht]
    apply integrand_end hz hx he _ (hh s hx he)
    rw [upper,abs_of_nonneg (show 0 ≤ (s-z).im by rw [Complex.sub_im];linarith [le_abs_self z.im])]
  have h := hc hl hu (fun s hx ha => integrand_side hz hx ha (hs s hx ha))
  rw [norm_mul,Complex.norm_I,mul_one] at h
  linarith

end Quench.Potts.Interpolation
end
