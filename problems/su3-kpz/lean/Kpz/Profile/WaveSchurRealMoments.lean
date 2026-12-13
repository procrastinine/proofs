module

public import Kpz.Profile.WaveSchurExcess

/-!
# The real variance limit

The length and the mesh satisfy L h³ = 1. In these coordinates the
finite variance is multiplied by h². Its limit is twice the integral
of the primitive above the broken line through the limiting mean.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Schur

open Painleve

variable (T : Tilt)

/-- The excess integral represents the centered second moment. -/
theorem centered_second (y : ℝ) :
    (∫ x, (x-y^2)^2 ∂(edgeLaw T y : Measure ℝ)) =
      2*(∫ s, T.G |y| s - max (s-y^2) 0) := by
  have hi := edge_integrable T y 2
  have hj := (edge_integrable T y 1).const_mul (2*y^2)
  simp only [pow_one] at hj
  have he : (fun x : ℝ => (x-y^2)^2) = (fun x => (x^2-(2*y^2)*x)+y^4) := by
    funext x; ring
  rw [← edge_variance_integral T y,he,integral_add (hi.sub' hj) (integrable_const _),
    integral_sub hi hj, integral_const_mul, edge_mean, integral_const]
  simp only [probReal_univ,one_smul]
  ring

/-- Convergence for arbitrary signed tilts moving towards a real limit. -/
theorem variance_limit {M : ℕ → Mesh} {b : ℕ → ℝ} {y : ℝ}
    (hm : Tendsto (fun i => (M i).h) atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun i => (M i).h^2 * Axis.spread (M i).L (b i*(M i).h/2)) atTop
      (𝓝 (2*(∫ s, T.G |y| s - max (s-y^2) 0))) := by
  have h₁ := power_limit T hm hb 1
  simp only [pow_one,edge_mean] at h₁
  have h₂ := power_limit T hm hb 2
  rw [← edge_variance_integral T y,show y^4 = (y^2)^2 by ring]
  refine (h₂.sub (h₁.pow 2)).congr' ?_
  filter_upwards [sample_envelope hm hb] with i hi
  rw [(M i).scaled_mean hi,(M i).scaled_second hi,Mesh.area]
  ring

theorem continuous_excess :
    Continuous (fun y => ∫ s, T.G |y| s - max (s-y^2) 0) := by
  have h := ((continuous_power T 2).sub (continuous_id.pow 4)).div_const 2
  refine h.congr ?_
  intro y
  simp only [Pi.sub_apply,Pi.pow_apply,id_eq,edge_variance_integral]
  ring

end Kpz.Profile.Schur
