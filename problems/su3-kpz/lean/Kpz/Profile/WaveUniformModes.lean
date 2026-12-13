import Kpz.Profile.WaveUniformPotential
import Kpz.Profile.WaveUniformExchange

/-!
# Two fixed probes distinguish the limiting curves at large finite colour

The cubic spatial tails make both Fourier curves analytic, and their
different prefactors exclude a common dilation. The obstruction at two
frequencies is therefore stable under the limit in colour.
-/

noncomputable section

open Real Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour

open Painleve

open Kpz.Setting Kpz.Transport
variable {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
  {P : ℕ → ProbabilityMeasure ℝ}
variable {F W A B : ℝ → ℝ}

/-- One may choose any ratio greater than one before choosing the first
frequency and the number of colours. -/
theorem Converges.fixed_ratio (h : Converges G P g μ)
    (ht : TwoTails F W) (hF : Shape (density F 2)) (hW : Shape (density W 1))
    (hf : ∀ x, 0 ≤ density F 2 x) (hw : ∀ x, 0 ≤ density W 1 x)
    (he : response g = cosine (density F 2)) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ k in 𝓝[>] 0, ∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
      δ ≤ ⨅ a : Ioi (0:ℝ), max |response (G d) k - cosine (density W 1) (a*k)|
        |response (G d) (b*k) - cosine (density W 1) (a*(b*k))| := by
  have h₁ := hF.curve hf (ht.colour.dilation (by norm_num : (0:ℝ) < 2))
    (by positivity) (by positivity)
  have h₂ := hW.curve hw (ht.stationary.dilation zero_lt_one) (by positivity) (by positivity)
  refine h₁.two_frequency h₂ (distantGap_of_vanish (cosine_vanish hW.integrable hW.even))
    hb (fun _ ha => different_cosine ht hF hW ha) ?_
  intro k _
  rw [← he]
  exact h.response_limit k

/-- In particular, one small frequency and its double suffice to rule
out every dilation of the stationary curve. -/
theorem Converges.two_frequency (h : Converges G P g μ)
    (ha : Airy.Asymptotics A B) (hc : Airy.SmallError F (Airy.colourIntegral A B))
    (hs : Airy.SmallError W (Airy.stationaryIntegral A B))
    (hF : Shape (density F 2)) (hW : Shape (density W 1))
    (hf : ∀ x, 0 ≤ density F 2 x) (hw : ∀ x, 0 ≤ density W 1 x)
    (he : response g = cosine (density F 2)) :
    ∀ᶠ k in 𝓝[>] 0, ∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
      δ ≤ ⨅ a : Ioi (0:ℝ), max |response (G d) k - cosine (density W 1) (a*k)|
        |response (G d) (2*k) - cosine (density W 1) (a*(2*k))| :=
  h.fixed_ratio (ha.tails_of_reduction hc hs) hF hW hf hw he (by norm_num : (1:ℝ) < 2)

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)] {D : ∀ d, Cut (S d)}

/-- The spatial density determines the limiting frequency law from the
cut estimates, without an independent hypothesis on its characteristic
function. Each member of the approximating family is a fixed-colour
exchange limit. -/
theorem fixed_and_joint_of_shape (h : Exchange G P)
    (hF : Shape (density F 2)) (hf : ∀ x, 0 ≤ density F 2 x)
    (hp : 0 < potential (density F 2) 1 0)
    (hV : ∀ᶠ d in atTop, ∀ x, (D d).limitNorm x ^ 2 = Step.variance (G d) x)
    (hD : ∀ᶠ d in atTop, (D d).Finite)
    (hi : IteratedLimit D (fun x => √(potential (density F 2) 1 x)))
    (hb : BetweenEstimate D) (hd : DerivativeEstimate D) :
    (∃ μ, Converges G P (current (density F 2)) μ) ∧
    TendstoLocallyUniformly (fun d => Step.variance (G d)) (potential (density F 2) 1) atTop ∧
    ∀ (d : ℕ → ℕ) (L : ℕ → ℝ), Tendsto d atTop atTop → Tendsto L atTop atTop →
      TendstoLocallyUniformly (fun n x => (D (d n)).norm ((L n)^(-(1/3:ℝ))) x ^ 2)
        (potential (density F 2) 1) atTop := by
  have h₂ := hF.current_of_height hf hp
  have h₃ := hF.potential_current hf hp
  rw [← h₃] at hi ⊢
  refine fixed_and_joint h h₂ ?_ ?_ hV hD hi hb hd
  · rw [hF.response_current]
    exact cosine_continuous hF.integrable hF.even
  · rw [h₃]
    exact potential_nonneg hf _

/-- The joint length and colour limit and the two-frequency test at every
sufficiently large fixed colour. The quantitative comparison hypotheses
are on the cuts, before making any Fourier comparison. -/
theorem separation_of_cuts (h : Exchange G P)
    (ha : Airy.Asymptotics A B) (hc : Airy.SmallError F (Airy.colourIntegral A B))
    (hs : Airy.SmallError W (Airy.stationaryIntegral A B))
    (hF : Shape (density F 2)) (hW : Shape (density W 1))
    (hf : ∀ x, 0 ≤ density F 2 x) (hw : ∀ x, 0 ≤ density W 1 x)
    (hV : ∀ᶠ d in atTop, ∀ x, (D d).limitNorm x ^ 2 = Step.variance (G d) x)
    (hD : ∀ᶠ d in atTop, (D d).Finite)
    (hi : IteratedLimit D (fun x => √(potential (density F 2) 1 x)))
    (hb : BetweenEstimate D) (hd : DerivativeEstimate D) :
    (∃ μ, Converges G P (current (density F 2)) μ) ∧
    (∀ (d : ℕ → ℕ) (L : ℕ → ℝ), Tendsto d atTop atTop → Tendsto L atTop atTop →
      TendstoLocallyUniformly (fun n x => (D (d n)).norm ((L n)^(-(1/3:ℝ))) x ^ 2)
        (potential (density F 2) 1) atTop) ∧
    ∀ᶠ k in 𝓝[>] 0, ∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
      δ ≤ ⨅ a : Ioi (0:ℝ), max |response (G d) k - cosine (density W 1) (a*k)|
        |response (G d) (2*k) - cosine (density W 1) (a*(2*k))| := by
  obtain ⟨⟨μ,hμ⟩,_,hj⟩ := fixed_and_joint_of_shape h hF hf
    (hF.height_pos hf ((ha.tails_of_reduction hc hs).colour.dilation (by norm_num : (0:ℝ)<2))
      (by positivity) (by positivity)) hV hD hi hb hd
  exact ⟨⟨μ,hμ⟩,hj,hμ.two_frequency ha hc hs hF hW hf hw hF.response_current⟩

end Kpz.Profile.UniformColour
