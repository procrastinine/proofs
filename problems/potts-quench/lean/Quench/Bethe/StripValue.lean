module

public import Quench.Bethe.StripODE

/-!
# The cosine integral of the harmonic measure kernel
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


namespace Strip

variable {a b : ℝ}

private theorem ordered (ha : |a| < π) (hb : |b| < π) (hab : a < b) (t : ℝ) :
    mode t a = mode t b := by
  have h (u) (hu : u ∈ Icc a b) : HasDerivAt (mode t) 0 u :=
    mode_deriv (abs_lt.mpr ⟨(abs_lt.mp ha).1.trans_le hu.1,hu.2.trans_lt (abs_lt.mp hb).2⟩) t
  obtain ⟨u,_,he⟩ := exists_hasDerivAt_eq_slope (mode t) (fun _ => 0) hab
    (fun y hy => (h y hy).continuousAt.continuousWithinAt)
    (fun y hy => h y (Ioo_subset_Icc_self hy))
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hab.ne'))).symm

theorem mode_eq (hb : |b| < π) (t : ℝ) :
    constant t + t * (W t b + U t b) = mode t 0 * exp (t*b) := by
  have hz : |(0:ℝ)| < π := by simpa using pi_pos
  have he : mode t 0 = mode t b := by
    rcases lt_trichotomy b 0 with h|h|h
    · exact (ordered hb hz h t).symm
    · rw [h]
    · exact ordered hz hb h t
  rw [he,mode,exp_neg]
  field_simp

theorem W_neg (b t : ℝ) : W t (-b) = -W t b := by
  simp only [W,wave,sin_neg,cos_neg,neg_div,neg_mul,integral_neg]

theorem U_neg (b t : ℝ) : U t (-b) = U t b := by simp [U,companion]

theorem W_scale (hb : |b| < π) (t : ℝ) :
    t * W t b = mode t 0 * sinh (t*b) := by
  have h := mode_eq (b := -b) (by rwa [abs_neg]) t
  rw [U_neg,W_neg,mul_neg] at h
  rw [sinh_eq]
  linear_combination (mode_eq hb t - h) / 2

theorem W_centre (t : ℝ) : W t (π/2) = 2*π*density (t/2) := by
  let f (x : ℝ) := wave (π/2) x * cos (t*x)
  have he (x : ℝ) : f (π*x) = 2*(cos (2*π*x*(t/2))*density x) := by
    unfold f wave density
    rw [cos_pi_div_two,sin_pi_div_two,add_zero,show t*(π*x) = 2*π*x*(t/2) by ring]
    field_simp
  have h := Measure.integral_comp_mul_left f π
  simp_rw [he,integral_const_mul,density_pair.cosine,abs_of_pos (inv_pos.mpr pi_pos),
    smul_eq_mul] at h
  change (∫ x, f x) = _
  rw [eq_comm] at h
  field_simp at h
  linear_combination h

theorem W_value (hb : |b| < π) {t : ℝ} (ht : t ≠ 0) :
    W t b = 2*π*sinh (t*b)/sinh (t*π) := by
  have hh := W_scale (b := π/2) (by rw [abs_of_pos (by positivity)]; linarith [pi_pos]) t
  rw [W_centre,density,show π*(t/2)=t*(π/2) by ring] at hh
  have he := W_scale hb t
  have hs : sinh (t*(π/2)) ≠ 0 := sinh_ne_zero.mpr (by positivity)
  have hd := cosh_pos (t*(π/2))
  rw [show sinh (t*π) = 2 * sinh (t*(π/2)) * cosh (t*(π/2)) by
    simpa only [show 2*(t*(π/2))=t*π by ring] using sinh_two_mul (t*(π/2))]
  field_simp at hh ⊢
  apply mul_left_cancel₀ ht
  linear_combination sinh (t*π/2)*cosh (t*π/2) * he - sinh (t*b)*hh

end Strip

end Quench.Bethe
end
