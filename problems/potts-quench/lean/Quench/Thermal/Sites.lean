module

public import Quench.Thermal.Packet

/-!
# Identifying the spatial limit on smooth tests

Poisson summation is uniform over one Brillouin zone. Its error is of
order n⁻² times the total imaginary-time mass, which is bounded at each
fixed interior angle. This permits unbounded lattice momenta without
postulating a momentum tail bound in the approximating systems.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real ContDiff

namespace Quench.Thermal

def testedSites (μ : Measure Lab) (n θ : ℝ) (f : ℝ → ℝ) :=
  latticeSum n (fun r => midpoint μ r θ * (f r:ℂ))

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
  {N : ℕ → ℝ} {A c b a θ n C : ℝ} {μ : Measure Lab} {f : ℝ → ℝ}

theorem testedSites_bound (hn : 0 < n) (hz : ∀ᵐ q ∂μ, |q.1| ≤ π*n)
    (ht : ExponentialMoments μ Prod.snd) (hθ : θ ∈ Ioo 0 (2*π))
    (hs : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hC : 0 ≤ C)
    (hb : ∀ p, ‖packet f p‖ ≤ C * softWeight p) :
    ‖testedSites μ n θ f - ∫ q, testedMidpoint θ f q ∂μ‖ ≤
      C * (n^2)⁻¹ * aliasMass * (∫ q, energyFactor (π-θ) q ∂μ) := by
  have hc := hs.continuous
  have hi := ht.factor_integrable hθ
  let F (q : Lab) (r : ℝ) := midpointWave r θ q * (f r:ℂ)
  have hu (q : Lab) (r : ℝ) (hr : r ∉ tsupport f) : F q r = 0 := by
    simp [F,image_eq_zero_of_notMem_tsupport hr]
  have hv (r : ℝ) : Integrable (fun q => F q r) μ := by
    refine (hi.mul_const ‖f r‖).mono' (by unfold F midpointWave;fun_prop)
      (ae_of_all _ fun q => ?_)
    simp only [F,norm_mul,midpointWave_energy,norm_real]
    exact le_rfl
  obtain ⟨h₁,h₂⟩ := latticeSum_integral hn hk.isCompact hu hv
  have he : (∫ q, latticeSum n (F q) ∂μ) = testedSites μ n θ f := by
    rw [h₂]
    simp only [F,integral_mul_const]
    rfl
  obtain ⟨a,ha,hh⟩ := angle_margin hθ
  have h₃ := (testedMidpoint_controlled hh hs hk).integrable
    (attenuate_integrable (energyWeight_positive _) 0 (ht a ha))
  rw [← he,← integral_sub h₁ h₃,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
  filter_upwards [hz] with q hq
  have heq : latticeSum n (F q) =
      Quench.sample n (fun r => (f r:ℂ)) q.1 * ↑(energyFactor (π-θ) q) := by
    simp only [F,latticeSum,midpointWave_factor,Quench.sample,
      mul_right_comm (wave _ _) (↑(energyFactor _ _):ℂ),tsum_mul_right]
    rw [mul_assoc]
  rw [heq,testedMidpoint,← sub_mul,norm_mul,norm_real,Real.norm_of_nonneg
    (show 0 ≤ energyFactor _ q from (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right
    (sample_bound hn hq (continuous_ofReal.comp hc)
      (hk.comp_left ofReal_zero) hC hb) (Real.exp_pos _).le

theorem Chain.sites_limit (h : Chain ν σ N A c b) [IsFiniteMeasureOnCompacts μ]
    (hl : CompactLimit ν atTop μ) (hθ : θ ∈ Ioo 0 (2*π)) (hs : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) :
    Tendsto (fun i => testedSites (ν i) (N i) θ f) atTop
      (𝓝 (∫ r : ℝ, midpoint μ r θ * (f r:ℂ))) := by
  have hm := h.limit_moments hl
  rw [← testedMidpoint_integral hm hθ hs.continuous hk]
  obtain ⟨C,hC,hb⟩ := packet_bound hs hk
  have h₁ := h.tested_limit hl hθ hs hk
  have h₂ : Tendsto (fun i =>
      testedSites (ν i) (N i) θ f - ∫ q, testedMidpoint θ f q ∂ν i) atTop (𝓝 0) := by
    have hx : Tendsto (fun i => ((N i)^2)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp h.diverges |>.inv_tendsto_atTop
    have hu := ((hx.const_mul C).mul_const aliasMass).mul_const (A * min 1 (width θ) ^ (-b))
    simp only [mul_zero,zero_mul] at hu
    refine squeeze_zero_norm' (.of_forall fun i => ?_) hu
    refine (testedSites_bound (h.pos i) (h.zone i) (h.moments i) hθ hs hk hC hb).trans
      (mul_le_mul_of_nonneg_left (h.zero_bound i hθ) ?_)
    exact mul_nonneg (by positivity) aliasMass_nonneg
  simpa only [sub_add_cancel,zero_add] using h₂.add h₁

theorem Chain.cell_integrable (h : Chain ν σ N A c b) (i : ℕ)
    (hθ : θ ∈ Ioo 0 (2*π)) :
    Integrable (fun r => pair (ν i) (sitePoint (N i) r) θ) := by
  refine ((spaceBound_integrable A h.rate h.local_power).mul_const (angleBound b θ)).mono'
    (((h.moments i).spatial_continuous hθ).measurable.comp
      (sitePoint_measurable _)).aestronglyMeasurable ?_
  have hr : ∀ᵐ r : ℝ, r ≠ 0 := by rw [ae_iff];simp
  exact hr.mono fun _ h₀ => h.cell i h₀ hθ

theorem Chain.cell_test_integrable (h : Chain ν σ N A c b) (i : ℕ)
    (hθ : θ ∈ Ioo 0 (2*π)) (hc : Continuous f) (hk : HasCompactSupport f) :
    Integrable (fun r => pair (ν i) (sitePoint (N i) r) θ * f (sitePoint (N i) r)) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  exact (h.cell_integrable i hθ).mul_bdd (c := C)
    (hc.measurable.comp (sitePoint_measurable _)).aestronglyMeasurable
    (ae_of_all _ fun _ => hC _)

theorem Chain.cell_limit (h : Chain ν σ N A c b) [IsFiniteMeasureOnCompacts μ]
    (hl : CompactLimit ν atTop μ) (hθ : θ ∈ Ioo 0 (2*π)) (hs : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) :
    Tendsto (fun i => ∫ r, pair (ν i) (sitePoint (N i) r) θ * f (sitePoint (N i) r))
      atTop (𝓝 (∫ r, pair μ r θ * f r)) := by
  have ht := h.sites_limit hl hθ hs hk
  have he (i : ℕ) : testedSites (ν i) (N i) θ f =
      ↑(∫ r, pair (ν i) (sitePoint (N i) r) θ * f (sitePoint (N i) r)) := by
    rw [testedSites]
    simp only [(h.reflection i).real,← ofReal_mul]
    rw [latticeSum_cells (h.pos i) (h.cell_test_integrable i hθ hs.continuous hk).ofReal,
      integral_complex_ofReal]
  simp only [he,(h.limit_reflections hl).real,← ofReal_mul,integral_complex_ofReal] at ht
  simpa only [Function.comp_def,ofReal_re] using continuous_re.continuousAt.tendsto.comp ht

end Quench.Thermal
end
