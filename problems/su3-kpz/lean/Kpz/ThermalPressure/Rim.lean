import Kpz.ThermalPressure.Hol

/-!
# Cauchy bounds on the central rapidity difference
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Metric

lemma first_order {f : ℂ → ℂ} {δ M : ℝ}
    (hδ : 0 < δ) (hs : δ ≤ 1/4) (hm : 0 ≤ M)
    (h : ∀ v, ‖v-z‖ ≤ δ⁻¹ → AnalyticAt ℂ f v ∧ ‖f v‖ ≤ M)
    (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖f (z+w) - (f z + w*deriv f z)‖ ≤ 2*M*(2*δ)^2 := by
  let g := fun t : ℂ => f (z+t*w)
  have hu (t : ℂ) (ht : t ∈ ball (0:ℂ) δ⁻¹) : ‖z+t*w-z‖ ≤ δ⁻¹ := by
    rw [add_sub_cancel_left,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans (mem_ball_zero_iff.mp ht).le
  have hg : Tube g δ M := by
    refine ⟨hδ,hs,hm,fun t ht => ?_,fun t ht => (h _ (hu t ht)).2⟩
    exact ((h _ (hu t ht)).1.differentiableAt.comp (f:=fun t => z+t*w) t
      (by fun_prop)).differentiableWithinAt
  have hd : deriv g 0 = w * deriv f z := by
    have hd₁ := ((hasDerivAt_id' (0:ℂ)).mul_const w).const_add z
    have ht := (h _ (hu 0 (mem_ball_self (inv_pos.mpr hδ)))).1.differentiableAt.hasDerivAt
    have hx : deriv g 0 = deriv f (z+0*w) * (1*w) :=
      (ht.comp (h₂:=f) (h:=fun t => z+t*w) 0 hd₁).deriv
    rw [hx,one_mul,zero_mul,add_zero,mul_comm]
  have hh := hg.tail 2
  simpa [Finset.sum_range_succ,Tube.term,hd,show g 1 = f (z+w) by simp [g],
    show g 0 = f z by simp [g]] using hh

lemma central {f : ℂ → ℂ} {δ M : ℝ}
    (hδ : 0 < δ) (hs : δ ≤ 1/4) (hm : 0 ≤ M)
    (h : ∀ v, ‖v-z‖ ≤ δ⁻¹ → AnalyticAt ℂ f v ∧ ‖f v‖ ≤ M) :
    ‖f (z+tip) + f (z-tip) - 2*f z‖ ≤ 16*M*δ^2 := by
  have ha := first_order hδ hs hm h tip tip_small
  have hb := first_order hδ hs hm h (-tip) (by simpa using tip_small)
  rw [←sub_eq_add_neg] at hb
  rw [show f (z+tip)+ f (z-tip) - 2*f z =
    f (z+tip) - (f z+tip*deriv f z) + (f (z-tip) - (f z+ -tip*deriv f z)) by ring]
  exact (norm_add_le ..).trans ((add_le_add ha hb).trans_eq (by ring))

variable {F : Family d} {p q : ℕ}

lemma Growth.disk (h : Growth p q F) (hh : Hol F) :
    ∃ C A : ℝ, 0 ≤ C ∧ 4 ≤ A ∧ Remote fun (i : RowIndex d) z =>
      A / scale i z ≤ 1/4 ∧ ∀ v, ‖v-z‖ ≤ (A/scale i z)⁻¹ →
      AnalyticAt ℂ (F i) v ∧ ‖F i v‖ ≤ C * width i^p / scale i z^q := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨A,hA,H⟩ := (Remote.and hh h).thick
  refine ⟨C * 2^q,A,by positivity,hA,(H.and (Remote.far d (4*A))).mono ?_⟩
  intro i z he
  have hs := zero_lt_one.trans_le (scale_one i z)
  refine ⟨(div_le_iff₀ hs).mpr (by linarith [he.2]),?_⟩
  intro v hv
  rw [inv_div] at hv
  obtain ⟨ha,hv'⟩ := he.1 v hv
  refine ⟨ha,hv'.trans ?_⟩
  have hh : scale i z ≤ 2*scale i v := by
    rw [le_div_iff₀ (by linarith : 0 < A)] at hv
    nlinarith [scale_change i z v,norm_nonneg (v-z)]
  have h₁ := zero_lt_one.trans_le (scale_one i v)
  have hw := width_pos i
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hh q)
    (by positivity)).trans_eq (by rw [mul_pow];ring)

lemma Growth.central (h : Growth p q F) (hh : Hol F) :
    Growth p (q+2) (rim F - (2:ℂ) • F) := by
  obtain ⟨C,A,hC,hA,h⟩ := h.disk hh
  refine ⟨16*C*A^2,by positivity,h.mono ?_⟩
  intro i z he
  have hs := zero_lt_one.trans_le (scale_one i z)
  have hw := width_pos i
  have ha : 0 < A := by linarith
  exact (ThermalPressure.central (by positivity) he.1 (by positivity) he.2).trans_eq
    (by rw [pow_add];ring)

end Kpz.ThermalPressure
