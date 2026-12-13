import Kpz.Profile.SharpPhysical
import Kpz.Profile.WaveStepFourier
import Kpz.Profile.WaveStepResidual

/-!
# The response of the exchange chain to a step

One frequency law describes the change in the step at all nonzero
positions and determines the limiting response in a shrinking window.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

open Step

theorem exchange_step (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ (G : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) (δ : ℝ),
      StrongLimit q G ∧ FrequencyLaw G μ ∧
      Tendsto (rescaledFrequency hH h0 ht) (𝓝[≠] 0) (𝓝 μ) ∧
      Convergence q (profile μ) δ ∧
      (∀ x, profile μ (-x) = -profile μ x) ∧
      (∀ x, x ≠ 0 → ContinuousAt (profile μ) x ∧
        HasDerivAt (gamma G) (-2 * profile μ x) x) ∧
      Tendsto (profile μ) (𝓝[>] 0) (𝓝 ((μ : Measure ℝ).real ({0}ᶜ) / 2)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |profile μ x| ≤ C * (1 + |x|)^(-(3/2):ℝ)) ∧
      LipschitzWith ⟨220/π,by positivity⟩ (gamma G) ∧
      Integrable (profile μ) ∧
      2 * (∫ x in Ioi (0:ℝ), profile μ x) = gamma G 0 ∧
      gamma G 0 = momentCoefficient G 1 ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x, |gamma G x| ≤ C*(1+|x|)^(-5/4:ℝ)*log (2+|x|)^11) ∧
      Integrable (gamma G) ∧
      (∫ x, gamma G x) = 2 * G 0 ∧
      ∀ a : ℝ → ℝ, Tendsto a atTop (𝓝[>] 0) →
        Tendsto (fun t => a t * |t|^(δ/2)) atTop atTop →
        Tendsto (fun t => window (ct q t) (|t|^(2/3:ℝ)) (a t)) atTop
          (𝓝 ((μ : Measure ℝ).real {0})) := by
  let : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨_,G,_,h,_,_,_,_,hdc,hgi,hgt,_⟩ := exchange_profile hd hH h0 ht
  obtain ⟨μ,hμ,hν⟩ := h.frequency_law hd hH h0 ht
  obtain ⟨δ,hδ⟩ := strong_step h hd hH h0 ht hμ
  have he := h.even hd hH h0 ht
  have hi := h.integrable hd hH h0 ht
  have h₁ := first_frequency h hd hH h0 ht hμ
  have hp := profile_integrable h₁
  exact ⟨G,μ,δ,h,hμ,hν,hδ,profile_odd μ,
    fun _ hx => ⟨profile_continuousAt μ hx,gamma_derivative h.continuous he hi hμ hx⟩,
    profile_centre μ,profile_decay μ h₁,gamma_lipschitz h.continuous he hi hμ,hp,
    profile_mass h.continuous he hi hμ hgi hp,gamma_origin he,hdc,hgi,by simpa using hgt 0,
    fun _ ha hw => hδ.residual hH h0 ht hp (t := id)
      ((eventually_gt_atTop (0:ℝ)).mono fun _ ht' => ht'.ne') ha hw⟩

end Kpz.Profile
