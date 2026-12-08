import Kpz.Noise.Defs
import Mathlib.Analysis.Fourier.FourierTransform

/-! The infinite-volume correlation of the dissipative colour dynamics and its Gaussian scaling
limit (thm:noise-diffusion (ii)), as a statement.

This file imports only Mathlib and `Kpz.Noise.Defs`. The ring correlation
`τ(q_0 e^{t𝓛_L} q_x) / χ` of the ring of `L` sites is `ringCorr`; the statement
`NoiseGaussianLimit` asserts that it converges as `L → ∞` to an absolutely summable
`c_t(x)`, and that `c_t` is diffusive with the diffusion constant `𝒟 = r + J²/r`. -/

noncomputable section
open Matrix Real Filter Topology MeasureTheory
open scoped FourierTransform

namespace Kpz.Noise

/-- The ring correlation `τ(q_0 e^{t𝓛} q_x) / χ` on the ring of `L` sites (thm:noise-diffusion
(ii)), the integer `x` being read modulo `L`. It is set to `0` when `L = 0`. -/
def ringCorr (d L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ) (J r t : ℝ) (x : ℤ) : ℂ :=
  if h : 0 < L then
    ntrace (siteOp (⟨0, h⟩ : Fin L) q *
        evolution J r t (siteOp (ringAdd (⟨0, h⟩ : Fin L) x) q : Op d L)) /
      (susceptibility q : ℂ)
  else 0

/-- **The infinite-volume correlation is diffusive with `𝒟 = r + J²/r`** (thm:noise-diffusion,
consequence (ii)), as a statement.

Fix the number of colours `d`, a nonzero traceless Hermitian one-site matrix `q`, a real `J` and
`r > 0`. There is a function `c : ℝ → ℤ → ℂ` (the infinite-volume correlation `c_t(x)`) such that

* for every `t ≥ 0` and every integer `x`, the ring correlation `τ(q_0 e^{t𝓛_L} q_x) / χ`
  (`x` read modulo `L`) converges to `c_t(x)` as `L → ∞`;
* for every `t ≥ 0`, `x ↦ c_t(x)` is absolutely summable over `ℤ`;
* for every continuous integrable `φ : ℝ → ℂ` whose Fourier transform `𝓕 φ` is integrable (every
  Schwartz function is such a `φ`) and every `τ₀ > 0`, with `t = τ₀ / ε²`, the sums
  `Σ_x φ(εx) c_t(x)` converge and tend to `∫ φ(u) e^{-u²/(4𝒟τ₀)} / √(4π𝒟τ₀) du` as `ε ↓ 0`.

The manuscript states the last item for Schwartz functions; the hypothesis used here is weaker.
The absolute summability makes the sums `Σ_x φ(εx) c_t(x)` absolutely convergent, because such
a `φ` is bounded. -/
def NoiseGaussianLimit : Prop :=
  ∀ (d : ℕ) (q : Matrix (Fin d) (Fin d) ℂ), qᴴ = q → q ≠ 0 → trace q = 0 →
  ∀ J r : ℝ, 0 < r →
  ∃ c : ℝ → ℤ → ℂ,
    (∀ t : ℝ, 0 ≤ t → ∀ x : ℤ,
      Tendsto (fun L : ℕ => ringCorr d L q J r t x) atTop (𝓝 (c t x))) ∧
    (∀ t : ℝ, 0 ≤ t → Summable fun x : ℤ => ‖c t x‖) ∧
    ∀ φ : ℝ → ℂ, Continuous φ → Integrable φ → Integrable (𝓕 φ) →
    ∀ τ₀ : ℝ, 0 < τ₀ →
      (∀ ε : ℝ, 0 < ε → Summable fun x : ℤ => φ (ε * x) * c (τ₀ / ε ^ 2) x) ∧
      Tendsto (fun ε : ℝ => ∑' x : ℤ, φ (ε * x) * c (τ₀ / ε ^ 2) x) (𝓝[>] 0)
        (𝓝 (∫ u : ℝ, φ u *
          ((Real.exp (-u ^ 2 / (4 * diffusionConstant J r * τ₀)) /
            Real.sqrt (4 * π * diffusionConstant J r * τ₀) : ℝ) : ℂ)))

end Kpz.Noise
