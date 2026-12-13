module

public import Quench.Thermal.Reflections

/-!
# Compact spectral limits tested by spatial packets

A smooth test in the spatial coordinate suppresses large momentum.
The residual factor of energy after the compact cutoff is absorbed by
a slightly stronger exponential moment, available inside the strip.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real ContDiff

namespace Quench.Thermal

def testedMidpoint (θ : ℝ) (f : ℝ → ℝ) (q : Lab) :=
  packet f q.1 * ↑(energyFactor (π-θ) q)

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
  {N : ℕ → ℝ} {A c b a θ : ℝ} {μ : Measure Lab} {f : ℝ → ℝ}

theorem packet_linear (hs : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖packet f p‖ * (1+|p|) ≤ C := by
  obtain ⟨C,hC,hb⟩ := packet_bound hs hk
  refine ⟨C,hC,fun p => (mul_le_mul_of_nonneg_right (hb p) (by positivity)).trans ?_⟩
  have hp : 0 < 1+|p| := by positivity
  rw [softWeight,sq,mul_assoc, mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
  exact mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _)))

theorem damped_linear {s t : ℝ} (hs : s < t) {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (s*y) * (1+y) ≤ (1+(t-s)⁻¹) * Real.exp (t*y) := by
  have hd := sub_pos.mpr hs
  have h₁ := Real.add_one_le_exp ((t-s)*y)
  have h₂ : y ≤ (t-s)⁻¹ * Real.exp ((t-s)*y) := by
    rw [le_inv_mul_iff₀ hd]
    linarith
  have h₃ : 1 ≤ Real.exp ((t-s)*y) := Real.one_le_exp_iff.mpr (mul_nonneg hd.le hy)
  have h₄ := add_le_add h₃ h₂
  rw [← one_mul (Real.exp _) ] at h₄
  have he : 1+y ≤ (1+(t-s)⁻¹) * Real.exp ((t-s)*y) := by
    rw [add_mul,one_mul]
    simpa using h₄
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add]
  ring_nf

theorem two_axis_bound {x y u v s t C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : u * (1+x) ≤ C)
    (he : v ≤ Real.exp (s*y)) (hs : s < t) :
    u * v ≤ C * (1+(t-s)⁻¹) * (Real.exp (t*y) / (1+max x y)) := by
  have hh : 1+max x y ≤ (1+x)*(1+y) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h];nlinarith
    · rw [max_eq_left h];nlinarith
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc C]
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hu hv)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul hc ((mul_le_mul_of_nonneg_right he (by positivity)).trans (damped_linear hs hy))
    (by positivity) ((mul_nonneg hu (by positivity)).trans hc)

theorem testedMidpoint_controlled (hθ : |π-θ| < a) (hs : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) :
    Controlled (attenuate 0 (energyWeight a)) (testedMidpoint θ f) := by
  obtain ⟨C,hC,hb⟩ := packet_linear hs hk
  refine ⟨(Continuous.mul ((packet_continuous hs.continuous hk).comp continuous_fst)
    (by unfold energyFactor;fun_prop)),C*(1+(a-|π-θ|)⁻¹),fun q => ?_⟩
  have hp : 0 < energyFactor (π-θ) q := Real.exp_pos _
  rw [testedMidpoint,norm_mul,norm_real,Real.norm_of_nonneg hp.le,attenuate,
    dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact two_axis_bound (abs_nonneg q.1) (abs_nonneg q.2) (norm_nonneg _) hp.le
    (hb _) (energyFactor_le (le_refl _) q) hθ

theorem Chain.tested_limit (h : Chain ν σ N A c b) [IsFiniteMeasureOnCompacts μ]
    (hl : CompactLimit ν atTop μ) (hθ : θ ∈ Ioo 0 (2*π)) (hs : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) :
    Tendsto (fun i => ∫ q, testedMidpoint θ f q ∂ν i) atTop
      (𝓝 (∫ q, testedMidpoint θ f q ∂μ)) := by
  obtain ⟨a,ha,hh⟩ := angle_margin hθ
  exact hl.attenuated 0 (energyWeight_positive a) (.of_forall fun i => h.energy i ha)
    (testedMidpoint_controlled hh hs hk)

theorem testedMidpoint_integral (h : ExponentialMoments μ Prod.snd)
    (hθ : θ ∈ Ioo 0 (2*π)) (hc : Continuous f) (hk : HasCompactSupport f) :
    (∫ q, testedMidpoint θ f q ∂μ) = ∫ r : ℝ, midpoint μ r θ * (f r:ℂ) := by
  have _ := h.finite
  let F (q : Lab) (r : ℝ) := midpointWave r θ q * (f r:ℂ)
  have hi := h.factor_integrable hθ
  have hj := hc.integrable_of_hasCompactSupport (μ := volume) hk
  have hm : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine (hi.mul_prod hj.norm).mono' (by unfold Function.uncurry F midpointWave;fun_prop)
      (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry,F,norm_mul,midpointWave_energy,norm_real]
    exact le_rfl
  have he (q : Lab) : (∫ r, F q r) = testedMidpoint θ f q := by
    simp only [F,midpointWave_factor,mul_right_comm (wave _ _) (↑(energyFactor _ _):ℂ),
      integral_mul_const]
    rfl
  have hf := integral_integral_swap hm
  simp only [he,F,integral_mul_const] at hf
  exact hf

end Quench.Thermal
end
