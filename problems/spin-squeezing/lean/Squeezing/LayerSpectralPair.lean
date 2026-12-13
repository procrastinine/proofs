module

public import Squeezing.LayerSpectralCriterion
public import Squeezing.SpectrumWeak
public import Squeezing.SpectrumVelocity

@[expose] public section

/-!
# Spectral separation at indistinguishable measured Gibbs states

The measured densities of the two magnets approach one another
in trace norm. Nevertheless one has a single limiting spectral line
and the other has strictly larger response at every growing time
below the square-root scale. We also express the response using the
full Gibbs expectation of the Heisenberg displacement.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open RotationSpectrum Filter
open scoped Topology

variable {κ β J m b : ℝ} {U : ℕ → ℝ}

namespace Form

variable (F : Form)

theorem joint_iff (p : Calibration J κ β m) :
    Tendsto (fun n => (F.spectrum p n).law.joint) atTop (𝓝 (jointNormal (β*F.effective κ β))) ↔
      F.b = 0 := by
  rw [←(F.spectrum_ordered p).joint_iff,(F.spectrum_ordered p).line_iff,F.spectrum_iff p]

def travel (J κ β m : ℝ) (n : ℕ) (u : ℝ) :=
  let α := F.spectralTemperature J κ β (n+1)
  let r := β * F.effective κ β
  r*(F.system (n+1) J κ m).travel α (u*(α/(r*scale.step n))) / u^2

theorem travel_limit (p : Calibration J κ β m) (hu : Window scale U) :
    Tendsto (fun n => F.travel J κ β m n (U n))
      atTop (𝓝 (F.a/F.effective κ β)) := by
  apply (F.spectrum_power p hu.small).congr'
  exact Eventually.of_forall fun n => (F.frame (n+1) J κ m).power
    (F.spectralTemperature_positive J κ p.temperature (n+1))
    (mul_pos p.temperature (F.effective_pos κ p.temperature.le)) (scale.pos n) (hu.pos n)

theorem trace_spectral (G : Form) (p : Calibration J κ β m)
    (he : F.a + F.d = G.a + G.d) (h : F.effective κ β = G.effective κ β) :
    Tendsto (fun n => traceNorm (F.reduced n J κ (F.spectralTemperature J κ β n) -
      G.reduced n J κ (G.spectralTemperature J κ β n))) atTop (𝓝 0) := by
  apply (F.trace_matched G p he h).congr'
  filter_upwards [F.spectralTemperature_eq p,G.spectralTemperature_eq p] with n hf hg
  rw [hf,hg]

end Form

theorem spectral_pair (p : Calibration J κ β m) (hb : 0 < b) :
    let F := uncoupled hb κ p.temperature
    let G := coupled hb
    (∀ᶠ n in atTop, Matched (plus n J κ β b) (F.spectralTemperature J κ β n) ∧
      Matched (minus n J κ b) (G.spectralTemperature J κ β n)) ∧
    Tendsto (fun n => traceNorm (F.reduced n J κ (F.spectralTemperature J κ β n) -
      G.reduced n J κ (G.spectralTemperature J κ β n))) atTop (𝓝 0) ∧
    Line (fun n => (F.spectrum p n).law) ∧ ¬ Line (fun n => (G.spectrum p n).law) ∧
    1 < 2*b/tuned b κ β ∧
    ∀ U : ℕ → ℝ, Window scale U →
      Tendsto (fun n => F.travel J κ β m n (U n)) atTop (𝓝 1) ∧
      Tendsto (fun n => G.travel J κ β m n (U n)) atTop (𝓝 (2*b/tuned b κ β)) := by
  let F := uncoupled hb κ p.temperature
  let G := coupled hb
  have ht := tuned_bounds hb κ p.temperature
  have hg : G.b ≠ 0 := (show 0 < 2*b by positivity).ne'
  refine ⟨?_,F.trace_spectral G p (same_trace hb κ p.temperature)
    (same_effective hb κ p.temperature),(F.spectrum_iff p).mpr rfl,
    fun h => hg ((G.spectrum_iff p).mp h),
    (one_lt_div (hb.trans ht.1)).mpr ht.2,?_⟩
  · filter_upwards [F.spectral_match p,G.spectral_match p] with n hf hg
    rw [plus_eq n _ _ p.temperature hb,minus_eq n _ _ hb]
    exact ⟨hf,hg⟩
  intro U hu
  have hf := F.travel_limit p hu
  rw [(F.ratio_eq κ p.temperature).mpr rfl] at hf
  have hg' := G.travel_limit p hu
  rw [show G.effective κ β = tuned b κ β from effective_minus hb κ β] at hg'
  exact ⟨hf,hg'⟩

end Squeezing.Layer.Thermal
