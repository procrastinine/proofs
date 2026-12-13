module

public import Mbl.LateTime.SmoothWindow

/-!
# Finite-time dephasing with no dimension factor

For a Fourier expansion indexed by pairs, a bound on the total
coefficient weight suffices. Its number of terms is unrestricted.
A nonnegative signal admits a relative estimate even if its pointwise
maximum is much larger than its mean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset

namespace Mbl.LateTime

variable {α : Type*} [Fintype α] {e d : α → ℝ} {c : α → α → ℂ} {F : ℝ → ℂ}
    {δ T : ℝ} {m : ℕ}

theorem dephasing (hδ : 0 < δ) (hT : 0 < T)
    (he : ∀ a b, e a ≠ e b → δ ≤ |e a - e b|)
    (hm : ∀ a, (univ.filter (fun b => e b = e a)).card ≤ m)
    (hn : ∀ a, 0 ≤ d a) (hd : ∑ a, d a ≤ 1)
    (hc : ∀ a b, e a ≠ e b → ‖c a b‖ ≤ (d a + d b)/2)
    (hf : ∀ t, F t = ∑ a, ∑ b, phase (e a - e b) t * c a b) (hb : ∀ t, ‖F t‖ ≤ 1) :
    ‖mean F T - ∑ a, ∑ b, if e a = e b then c a b else 0‖ ≤
      (2 + 16 * (m:ℝ)) / (T*δ) := by
  let z := ∑ a, ∑ b, if e a = e b then c a b else 0
  have ha := smoothing_error (continuous_pairs hf) hb T (inv_pos.mpr hδ)
  have hh := (smoothed_dephasing hδ he hm hn hc hf T 0).trans
    (mul_le_of_le_one_right (by positivity) hd)
  have ht : ‖(∫ t in (0:ℝ)..T, F t) - T • z‖ ≤ 2 * δ⁻¹ + 16 * m / δ := by
    rw [← sub_add_sub_cancel _ (smoothed F T 0 δ⁻¹) (T • z)]
    exact (norm_add_le _ _).trans (add_le_add ha hh)
  change ‖mean F T - z‖ ≤ _
  rw [mean, show T⁻¹ • (∫ t in (0:ℝ)..T, F t) - z =
       T⁻¹ • ((∫ t in (0:ℝ)..T, F t) - T • z) by
         rw [smul_sub, smul_smul, inv_mul_cancel₀ hT.ne', one_smul],
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hT]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)

theorem dephasing_upper (hδ : 0 < δ) (hT : 0 < T)
    (he : ∀ a b, e a ≠ e b → δ ≤ |e a - e b|)
    (hm : ∀ a, (univ.filter (fun b => e b = e a)).card ≤ m)
    (hn : ∀ a, 0 ≤ d a)
    (hc : ∀ a b, e a ≠ e b → ‖c a b‖ ≤ (d a + d b)/2)
    (hf : ∀ t, F t = ∑ a, ∑ b, phase (e a - e b) t * c a b) (hb : ∀ t, 0 ≤ (F t).re)
    (hmain : (∑ a, ∑ b, if e a = e b then c a b else 0).re ≤ ∑ a, d a) :
    (mean F T).re ≤ (1 + (1 + 16 * (m:ℝ)) / (T*δ)) * ∑ a, d a := by
  have ha := smoothing_upper (continuous_pairs hf) hb hT (inv_pos.mpr hδ)
  have hh := (Complex.re_le_norm _).trans
    (smoothed_dephasing hδ he hm hn hc hf (T+δ⁻¹) (-δ⁻¹))
  simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hh
  have hmain' := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ T+δ⁻¹)
  simp only [mean, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  refine (mul_le_mul_of_nonneg_left (ha.trans (sub_le_iff_le_add.mp hh))
    (by positivity : 0 ≤ T⁻¹)).trans ?_
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmain') (by positivity : 0 ≤ T⁻¹)).trans
  exact le_of_eq (by field_simp; ring)

end Mbl.LateTime
