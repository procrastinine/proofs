import Kpz.ModeExclusion.FejerSum

/-!
# Pointwise convergence of the rectangular Fourier weight

The normalized Fejér sum converges to the square of a sinc.
The identity below also holds at zero frequency.
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology Kpz.Transport
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

namespace Kpz.Profile.Gauge.Rectangular

variable {P R L h x y : ℝ} {j : ℕ}

lemma sinc_chord (x : ℝ) : x^2 * sinc (x/2)^2 = 2-2*cos x := by
  by_cases hx : x = 0
  · simp [hx]
  have he := Real.cos_two_mul_eq_one_sub (x/2)
  rw [show (2:ℝ)*(x/2) = x by ring] at he
  rw [sinc_of_ne_zero (div_ne_zero hx two_ne_zero),he]
  field_simp
  ring

lemma fejer_sinc (j : ℕ) (x : ℝ) :
    fejer j x * sinc (x/2)^2 = (j:ℝ)^2*sinc (j*x/2)^2 := by
  by_cases hx : x = 0
  · simp [hx,fejer,sq]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [mul_left_comm, sinc_chord, mul_comm,fejer_chord,← sinc_chord,mul_pow]
  ring

lemma cell_small (L p : ℝ) :
    Tendsto (fun j : ℕ => sinc (L/j*p/2)) atTop (𝓝 1) := by
  have he : Tendsto (fun j : ℕ => L/j*p/2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=L) |>.div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))).mul_const p).div_const 2
  simpa [Function.comp_def] using (continuous_sinc.tendsto 0).comp he

lemma fejer_limit (L p : ℝ) :
    Tendsto (fun j : ℕ => fejer j (L/j*p)/(j:ℝ)^2) atTop
      (𝓝 (sinc (L*p/2)^2)) := by
  have h := (cell_small L p).pow 2
  rw [one_pow] at h
  have he := (tendsto_const_nhds (x:=sinc (L*p/2)^2)).div h one_ne_zero
  rw [div_one] at he
  refine he.congr' ?_
  filter_upwards [h.eventually_ne one_ne_zero,eventually_gt_atTop (0:ℕ)]
    with j hj hj'
  have ha := fejer_sinc j (L/j*p)
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : (j:ℝ) ≠ 0)] at ha
  rw [Pi.div_apply,div_eq_div_iff hj (by positivity),mul_comm]
  exact ha.symm

end Kpz.Profile.Gauge.Rectangular
