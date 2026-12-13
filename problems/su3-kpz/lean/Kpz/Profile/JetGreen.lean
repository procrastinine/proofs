import Kpz.Profile.JetFlux

/-!
# Integrability of the Green coefficients on a single edge

The two denominators are comparable to the square of the width plus
the absolute rapidity. Keeping this dependence on the width allows
quadratic growth of a local phase error in rapidity.
-/

noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet

open Scatter.Cell

variable {a d : ℕ} {s b u x A B : ℝ}

lemma denom_lower (hs : 0 < s) (hb : s ≤ b) (u : ℝ) :
    (s+|u|)^2 ≤ 8 * denominator b u := by
  unfold denominator
  nlinarith [sq_abs u, sq_nonneg (s-|u|), mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b+s by linarith)]

lemma rational_bound (j : Fin 2) (z : ℝ) (hx : 0 < x) (hu : |u| ≤ x)
    (ha : x^2 ≤ 8*A) (hb : x^2 ≤ 8*B) :
    |rational j z u A B| ≤ 2048 * |z| / x ^ (4+j.val) := by
  have hA : 0 < A := by nlinarith [sq_pos_of_pos hx]
  have hB : 0 < B := by nlinarith [sq_pos_of_pos hx]
  have h0 : |z / (A*B)| ≤ 64 * |z| / x^4 := by
    rw [abs_div, abs_of_pos (mul_pos hA hB), div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = |z| * (x^2*x^2) := by ring
      _ ≤ |z| * ((8*A)*(8*B)) := by gcongr
      _ = _ := by ring
  have h1 : |2*u*(A⁻¹+B⁻¹)| ≤ 32 / x := by
    have ha' : A⁻¹ ≤ 8 / x^2 := by rw [← one_div,div_le_div_iff₀ hA (by positivity)]; linarith
    have hb' : B⁻¹ ≤ 8 / x^2 := by rw [← one_div,div_le_div_iff₀ hB (by positivity)]; linarith
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_pos (by positivity : 0 < A⁻¹+B⁻¹)]
    calc
      _ ≤ 2*x*(8/x^2+8/x^2) := by gcongr
      _ = _ := by field_simp; ring
  fin_cases j
  · norm_num [rational]
    exact h0.trans (by gcongr; norm_num)
  · norm_num [rational]
    norm_num at h1
    exact (mul_le_mul h0 h1 (by positivity) (by positivity)).trans_eq (by field_simp; ring)

theorem widthGreen_bound (ha : 1 ≤ a) (hs : 0 < s) (d : ℕ) (j : Fin 2) (u : ℝ) :
    |widthGreen d a j s u| ≤ 2048 * |s * (s + d) / (2 * π * d)| / (s+|u|)^(4+j.val) := by
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  exact rational_bound _ _ (by positivity) (by linarith)
    (denom_lower hs (by linarith) _) (denom_lower hs (by linarith) _)

lemma widthGreen_measurable (d a : ℕ) (j : Fin 2) (s : ℝ) :
    Measurable (widthGreen d a j s) := by
  unfold widthGreen rational denominator
  split <;> fun_prop

lemma widthGreen_integrable (ha : 1 ≤ a) (hs : 1 ≤ s) (d : ℕ) (j : Fin 2) :
    Integrable (widthGreen d a j s) := by
  have h : Integrable (fun u : ℝ => (1+u^2)⁻¹) := by
    simpa using integrable_inv_one_add_mul_sq (show (1:ℝ) ≠ 0 by norm_num)
  let c := 2048 * |s * (s + d) / (2 * π * d)|
  refine (h.const_mul c).mono' (widthGreen_measurable _ _ _ _).aestronglyMeasurable
    (.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, ← div_eq_mul_inv]
  have hp : 0 < s := by linarith
  refine (widthGreen_bound ha hp d j u).trans (div_le_div_of_nonneg_left
    (by positivity) (by positivity) ?_)
  calc
    1 + u^2 ≤ (s+|u|)^2 := by nlinarith [sq_abs u, mul_nonneg hp.le (abs_nonneg u)]
    _ ≤ (s+|u|)^(4+j.val) :=
      pow_le_pow_right₀ (by linarith [abs_nonneg u]) (by omega)

end Kpz.Profile.Cut.Jet
