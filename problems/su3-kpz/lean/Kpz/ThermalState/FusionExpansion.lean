import Kpz.ThermalState.FusionProbability

/-!
# Consequences of the expansion of a rectangular end
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def variance (i : RowIndex d) :=
  amplitude i.1 * width i * (width i+d) / (d:ℝ)^2

def scale (i : RowIndex d) (z : ℂ) : ℝ := width i + |z.re|

def quadratic (i : RowIndex d) (z : ℂ) :=
  z^2 + ((width i:ℂ) + (height i.1:ℂ))^2 / 4

def leading (i : RowIndex d) (z : ℂ) := (variance i : ℂ) / (quadratic i z)^2

/-- Only the value estimate on the strip is used for the curvature comparison. -/
def Expansion (F : Family d) (J : ℝ) : Prop :=
  ∃ C L : ℝ, 0 ≤ C ∧ ∀ i z, Jet.Strip.inside z → L ≤ scale i z →
    ‖F i z - J * leading i z‖ ≤ C * width i^2 / scale i z^5

lemma width_one (i : RowIndex d) : 1 ≤ width i := by
  unfold width; exact le_add_of_nonneg_left (by positivity)

lemma scale_one (i : RowIndex d) (z : ℂ) : 1 ≤ scale i z :=
  (width_one _).trans (le_add_of_nonneg_right (abs_nonneg _))

lemma width_scale (i : RowIndex d) (z : ℂ) : width i ≤ scale i z :=
  le_add_of_nonneg_right (abs_nonneg _)

lemma variance_bound (i : RowIndex d) : variance i ∈ Set.Icc (0:ℝ) ((1+d)*width i^2) := by
  have ha : 0 < amplitude i.1 := zero_lt_one.trans_le (amplitude_one _)
  have hb : (height i.1:ℝ) ≤ d := by exact_mod_cast (height_lt i.1).le
  have hc : amplitude i.1 ≤ (d:ℝ)^2 := by
    rw [amplitude,sq]
    exact mul_le_mul hb (sub_le_self _ (by positivity)) (by linarith) (by positivity)
  have hd : (0:ℝ) < d := by exact_mod_cast (Nat.zero_le _).trans_lt (height_lt i.1)
  have hw := width_pos i
  unfold variance
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have hm : width i + d ≤ width i * (1+d) := by
    nlinarith [width_one i]
  exact (show _ ≤ (d:ℝ)^2 * width i * (width i * (1+d)) by gcongr).trans_eq (by ring)

lemma scale_denom (i : RowIndex d) {z : ℂ} (hz : Jet.Strip.inside z) :
    scale i z ^ 2 ≤ 8 * ‖quadratic i z‖ := by
  have hr : (quadratic i z).re = z.re^2 - z.im^2 +
      (width i + height i.1)^2 / 4 := by
    rw [quadratic,← Complex.ofReal_natCast,← Complex.ofReal_add,
      ← Complex.ofReal_pow, Complex.add_re]
    simp [sq,Complex.mul_re]
  have he := (le_abs_self _).trans (Complex.abs_re_le_norm (quadratic i z))
  rw [hr] at he
  have ht : (1:ℝ) ≤ height i.1 := by exact_mod_cast height_pos _
  have hh : z.im^2 ≤ (1/2:ℝ)^2 := by
    rw [←sq_abs z.im]
    exact pow_le_pow_left₀ (abs_nonneg _) hz _
  unfold scale
  nlinarith [sq_abs z.re,sq_nonneg (width i - |z.re|),width_pos i,
    mul_le_mul_of_nonneg_left ht (width_pos i).le]

lemma leading_bound (i : RowIndex d) {z : ℂ} (hz : Jet.Strip.inside z) :
    ‖leading i z‖ ≤ 64*(1+d) / scale i z ^ 2 := by
  have ht := scale_denom i hz
  have hs := zero_lt_one.trans_le (scale_one i z)
  have hq : 0 < ‖quadratic i z‖ := by nlinarith
  rw [leading,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (variance_bound i).1,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : variance i ≤ (1+d)*scale i z^2 :=
    (variance_bound i).2.trans (by have := width_pos i; gcongr; exact width_scale i z)
  calc
    _ ≤ ((1+d)*scale i z^2)*scale i z^2 := by gcongr
    _ = (1+d)*(scale i z^2)^2 := by ring
    _ ≤ (1+d)*(8*‖quadratic i z‖)^2 := by gcongr
    _ = _ := by ring

lemma leading_real (i : RowIndex d) (u : ℝ) :
    leading i u =
      (variance i / (denominator (width i + height i.1) u)^2 : ℝ) := by
  unfold leading quadratic denominator
  push_cast
  rfl

end Kpz.ThermalState.Fusion
