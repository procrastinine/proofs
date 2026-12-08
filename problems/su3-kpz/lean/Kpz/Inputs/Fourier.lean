import TauCeti.Analysis.Bochner.CharFun.Bochner
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Bochner's theorem and Lévy's continuity theorem on `ℝ`

* `Kpz.Inputs.IsPosDef φ`: positive definiteness in the textbook sense,
  `Σ_{i,j} z_i \bar z_j φ(t_i - t_j) ≥ 0` for all finite families.
* `bochner`: a continuous positive definite function is the characteristic function of a finite
  Borel measure (from TauCeti's finite-measure Bochner theorem).
* `levy`: if the characteristic functions of probability measures `μ_n` converge pointwise to the
  characteristic function of a probability measure `μ`, then `μ_n → μ` weakly (from Mathlib).
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace Kpz.Inputs

/-- Positive definiteness in the textbook sense: `Σ_{i,j} z_i \bar z_j φ(t_i - t_j)` is real
and nonnegative for all finite families. -/
def IsPosDef (φ : ℝ → ℂ) : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ) (t : Fin n → ℝ),
    0 ≤ (∑ i, ∑ j, z i * conj (z j) * φ (t i - t j)).re ∧
      (∑ i, ∑ j, z i * conj (z j) * φ (t i - t j)).im = 0

end Kpz.Inputs

namespace Kpz.Inputs

/-- **Bochner's theorem** on `ℝ`: a continuous positive definite function is the characteristic
function of a finite Borel measure. -/
theorem bochner (φ : ℝ → ℂ) (hcont : Continuous φ) (hpos : Kpz.Inputs.IsPosDef φ) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t : ℝ, charFun μ t = φ t := by
  have h : TauCeti.IsPositiveDefiniteSub φ := by
    intro n c t
    obtain ⟨hre, him⟩ := hpos n c t
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
  obtain ⟨μ, ⟨hfin, hφ⟩, _⟩ := (TauCeti.bochner_charFun φ).mp ⟨hcont, h⟩
  exact ⟨μ, hfin, congrFun hφ⟩

/-- **Lévy's continuity theorem** on `ℝ`, in the form with a given limit: if the characteristic
functions of probability measures `μ_n` converge pointwise to the characteristic function of a
probability measure `μ`, then `μ_n → μ` weakly. -/
theorem levy (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (h : ∀ t : ℝ, Tendsto (fun n => charFun (μs n : Measure ℝ) t) atTop
      (𝓝 (charFun (μ : Measure ℝ) t))) :
    Tendsto μs atTop (𝓝 μ) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun h

end Kpz.Inputs
