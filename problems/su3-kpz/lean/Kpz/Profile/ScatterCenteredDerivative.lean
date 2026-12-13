import Kpz.Profile.ScatterCellDomain

/-!
# The second derivative at the center of a cutoff difference

Subtracting the value of the cutoff at the center removes the second
derivative of the Green function from the result. Differentiation in a
rescaled variable gives one factor of the width scale per derivative.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Kpz.Profile.Scatter.Cell

lemma differentiable_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t := by
  have h₁ : ContDiffAt ℝ 1 f x := h.of_le (by simp)
  exact (h₁.eventually (by simp)).mono fun _ he => he.differentiableAt (by simp)

lemma centered_derivative {c f : ℝ → ℝ} {x : ℝ} (hc : ContDiffAt ℝ ∞ c x)
    (hf : ContDiffAt ℝ ∞ f x) :
    deriv (deriv (fun y => (c y - c x) * f y)) x =
      2 * deriv c x * deriv f x + deriv (deriv c) x * f x := by
  have g : deriv (fun y => (c y - c x) * f y) =ᶠ[𝓝 x]
      (fun y => deriv c y * f y + (c y - c x) * deriv f y) := by
    filter_upwards [differentiable_near hc, differentiable_near hf] with y hy hz
    rw [deriv_fun_mul (hy.sub_const _) hz, deriv_sub_const]
  have hc₁ := hc.differentiableAt (by simp)
  have hf₁ := hf.differentiableAt (by simp)
  have hc₂ := (hc.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  have hf₂ := (hf.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  have h₁ := hc₂.hasDerivAt.mul hf₁.hasDerivAt
  have h₂ := (hc₁.hasDerivAt.sub_const (c x)).mul hf₂.hasDerivAt
  rw [g.deriv_eq]
  exact ((h₁.add h₂).congr_deriv (by ring)).deriv

lemma second_scale (f : ℝ → ℝ) (M y : ℝ) :
    deriv (deriv (fun t => f (M * t))) y = M ^ 2 * deriv (deriv f) (M * y) := by
  have h : deriv (fun t => f (M * t)) = fun t => M * deriv f (M * t) := by
    funext t
    exact deriv_comp_mul_left M f t
  rw [h, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, sq, mul_assoc]

lemma second_slice {f : Point → ℝ} {x z h : ℝ} {θ : Direction}
    (hf : ContDiffAt ℝ ∞ f (x, z, h, θ)) :
    deriv (deriv (fun t => f (t, z, h, θ))) x = dx (dx f) (x, z, h, θ) := by
  have hc : ContinuousAt (fun t => (t, z, h, θ)) x := by fun_prop
  have g : deriv (fun t => f (t, z, h, θ)) =ᶠ[𝓝 x] (fun t => dx f (t, z, h, θ)) := by
    filter_upwards [hc.eventually (differentiable_near hf)] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (z, h, θ)))).deriv
  exact g.deriv_eq.trans (hasDerivAt_slice (dx_smooth hf)).deriv

end Kpz.Profile.Scatter.Cell
