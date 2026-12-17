import Kpz.ThermalState.FusionExpansion

/-!
# Strip decay and integrated bounds from a rectangular expansion
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


variable {F : Family d} {J C L : ℝ}

lemma Expansion.bound (h : Expansion F J) :
    ∃ C L : ℝ, 0 ≤ C ∧ ∀ i z, Jet.Strip.inside z → L ≤ scale i z →
      ‖F i z‖ ≤ C / scale i z ^ 2 := by
  obtain ⟨C,L,hC,h⟩ := h
  refine ⟨C + |J| * (64*(1+d)),L,by positivity,fun i z hz hL => ?_⟩
  have hs := scale_one i z
  have hs₀ : 0 < scale i z := by linarith
  have hw := width_pos i
  refine (norm_le_norm_sub_add _ ((J:ℂ)*leading i z)).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,add_div,mul_div_assoc]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (leading_bound i hz) (abs_nonneg J))
  refine (h i z hz hL).trans ?_
  have ht := (pow_le_pow_left₀ hw.le (width_scale i z) 2).trans
    (pow_le_pow_right₀ hs (by decide : 2 ≤ 3))
  calc
    _ ≤ C * scale i z ^ 3 / scale i z ^ 5 := by gcongr
    _ = _ := by field_simp

lemma Expansion.decays (h : Expansion F J) : Decays F := by
  obtain ⟨C,L,hC,h⟩ := h.bound
  intro ε hε
  refine ⟨max L (C/ε),fun i z hz hL => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
  refine (h i z hz h₁).trans ?_
  have hm := scale_one i z
  have hs := zero_lt_one.trans_le hm
  rw [div_le_iff₀ (by positivity)]
  change C/ε ≤ scale i z at h₂
  exact ((div_le_iff₀' hε).mp h₂).trans
    (mul_le_mul_of_nonneg_left (by nlinarith) hε.le)

lemma Expansion.integrable (h : Expansion F J) (ha : OnStrip F)
    (i : RowIndex d) : Integrable (realPart F i) := by
  obtain ⟨C,L,hC,h⟩ := h.bound
  obtain ⟨B,hB⟩ := ha.bounded i
  have h₀ := (norm_nonneg _).trans (hB _ (inside_real 0))
  refine (integrable_inv_one_add_sq.const_mul (C+B*L^2)).mono'
    (ha.continuous _).aestronglyMeasurable (.of_forall fun u => ?_)
  rw [Real.norm_eq_abs,← div_eq_mul_inv]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hs : 1+u^2 ≤ scale i u ^ 2 := by
    rw [scale,Complex.ofReal_re]
    nlinarith [sq_abs u,width_one i,mul_nonneg (width_pos i).le (abs_nonneg u)]
  by_cases hL : L ≤ scale i u
  · refine (h i _ (inside_real u) hL).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul (hB _ (inside_real u))
    (hs.trans (pow_le_pow_left₀ (zero_le_one.trans (scale_one _ _)) (le_of_not_ge hL) 2))
      (by positivity) h₀).trans (le_add_of_nonneg_left hC)

lemma Expansion.upper (h : Expansion F J) (hj : J ≤ 0) :
    ∃ C L : ℝ, 0 ≤ C ∧ ∀ i u, L ≤ width i →
      realPart F i u ≤ C * width i^2 / (width i + |u|)^5 := by
  obtain ⟨C,L,hC,h⟩ := h
  refine ⟨C,L,hC,fun i u hL => ?_⟩
  have hm := h i _ (inside_real u) (hL.trans (width_scale _ _))
  have ht := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hm)
  rw [scale,Complex.ofReal_re,leading_real,Complex.sub_re,
    ←Complex.ofReal_mul,Complex.ofReal_re] at ht
  have hh := mul_nonpos_of_nonpos_of_nonneg hj
    (div_nonneg (variance_bound i).1 (sq_nonneg (denominator (width i + height i.1) u)))
  unfold realPart
  linarith only [ht,hh]

lemma integrate_upper {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hc : 0 ≤ C)
    (hi : Integrable f) (hf : ∀ u, f u ≤ C*s^2 / (s+|u|)^5) :
    (∫ u, f u) ≤ C*π*s⁻¹^2 := by
  refine (integral_mono hi ((integrable_inv_one_add_mul_sq (inv_ne_zero hs.ne')).const_mul
    (C/s^3)) (fun u => ?_)).trans_eq ?_
  · refine (hf u).trans ?_
    have hu : 1 + (s⁻¹*u)^2 ≤ (s+|u|)^2 / s^2 := by
      field_simp
      nlinarith [sq_abs u,mul_nonneg hs.le (abs_nonneg u)]
    rw [← div_eq_mul_inv]
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) hu)
    have h₁ : s^3 ≤ (s+|u|)^3 := by gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
    calc
      _ = (C/(s+|u|)^3) / ((s+|u|)^2/s^2) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left hc (by positivity) h₁) (by positivity)
  · rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (inv_pos.mpr hs)]
    field_simp

end Kpz.ThermalState.Fusion
