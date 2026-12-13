module

public import Squeezing.PairFinite

@[expose] public section

/-!
# Cost at and near cancellation of the coherent precession
-/

noncomputable section
namespace Squeezing.PairNoise
open Filter
open scoped Topology

open ChainOperators Conjecture Mixed MixedNoise OAT
open scoped InnerProductSpace
open CubicTime Mixed.Diffusive
variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {s D e : ℕ → ℝ}

theorem normalized_shear {T : ℕ → ℝ} {K L : ℝ} (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => s k / Real.sqrt (particles (n k))) atTop (𝓝 K))
    (hr : Tendsto (fun k => s k / T k) atTop (𝓝 L)) :
    Tendsto (fun k => Mixed.shear (n k) 1 (s k/particles (n k)) / T k) atTop
      (𝓝 (L * Real.exp (-K^2/2))) := by
  have h := ((hr.mul (proportion hn 1)).mul (sinc_limit hn ht 1)).mul (cosine hn ht 1)
  simp only [one_mul,mul_one] at h
  apply h.congr'
  filter_upwards with k
  rw [Mixed.shear,sine]
  ring

theorem add_regression {M : ℕ → ℕ} {σ : ∀ k, Op (M k)} {T : ℕ → ℝ}
    {d b : ℝ} (hp : ∀ᶠ k in atTop, 0 ≤ T k)
    (hv : Tendsto (fun k => spinDet (σ k)/T k) atTop (𝓝 d))
    (hb : Tendsto (fun k => cross (σ k)/Real.sqrt (T k)) atTop (𝓝 b)) :
    Tendsto (fun k => secondY (σ k)/T k) atTop (𝓝 (d+b^2)) := by
  apply (hv.add (hb.pow 2)).congr'
  filter_upwards [hp] with k hk
  rw [div_pow,Real.sq_sqrt hk,spinDet,←add_div,sub_add_cancel]

namespace Approx

variable (h : Approx ρ s D e)
include h

theorem finite_response {L : ℝ}
    (hl : Tendsto (fun k => s k / Real.sqrt (1+D k)) atTop (𝓝 L)) :
    Tendsto (fun k => cross (ρ k) / Real.sqrt (1+D k)) atTop (𝓝 L) := by
  have hh := h.relative_shear.add (normalized_shear h.size h.early hl)
  norm_num at hh
  apply hh.congr'
  filter_upwards with k
  rw [←add_div,sub_add_cancel]

theorem bounded_variance {L : ℝ}
    (hl : Tendsto (fun k => s k / Real.sqrt (1+D k)) atTop (𝓝 L)) :
    Tendsto (fun k => spinDet (ρ k)/(1+D k)) atTop (𝓝 1) := by
  have hb := ((((hl.pow 2).mul (h.early.pow 4)).div_const 6).const_add 1)
  norm_num at hb
  have h₁ := h.variance.mul hb
  rw [mul_one] at h₁
  apply h₁.congr'
  filter_upwards [h.positive] with k hd
  have hn := size_pos (n k)
  have hw := prediction_pos (n k) (s k) hd
  rw [div_pow,div_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+D k),
    show Real.sqrt (particles (n k))^4 = particles (n k)^2 from by
      rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt hn.le]]
  field_simp
  unfold prediction bending
  field_simp
  ring

/-- If the response is L times the square root of a divergent residual
variance, the cost tends to 1/(1+L²) for either sign of L. -/
theorem crossover {L : ℝ} (hd : Tendsto D atTop atTop)
    (hl : Tendsto (fun k => s k / Real.sqrt (1+D k)) atTop (𝓝 L)) :
    Tendsto (fun k => cost (ρ k)) atTop (𝓝 (1/(1+L^2))) := by
  have hv := h.bounded_variance hl
  have hy := add_regression (h.positive.mono fun _ hk => by linarith)
    hv (h.finite_response hl)
  have hh : Tendsto (fun k => 1+D k) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hd
  simpa only [one_pow,one_mul] using
    cost_from_moments one_ne_zero (by positivity) h.centered hh h.contrast hy hv

theorem cancellation (hd : Tendsto D atTop atTop) {C : ℝ} (hs : ∀ᶠ k in atTop, |s k| ≤ C) :
    Tendsto (fun k => cost (ρ k)) atTop (𝓝 1) := by
  have h₀ : Tendsto (fun k => s k/Real.sqrt (1+D k)) atTop (𝓝 0) := by
    have hh : Tendsto (fun k => 1+D k) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hd
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _
      ((tendsto_const_nhds (x:=C)).div_atTop (Real.tendsto_sqrt_atTop.comp hh))
    filter_upwards [hs] with k hk
    rw [Function.comp_apply,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right hk (Real.sqrt_nonneg _)
  simpa using h.crossover hd h₀

end Approx

end Squeezing.PairNoise
