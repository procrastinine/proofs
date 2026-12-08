import Kpz.LaxChain.Interface

/-!
# Regular chains: lem:current-moments(i) and the weak continuity of `k ↦ I_k`

The interface `LChain` records the statements of the manuscript that the fibre argument needs.
Two further facts about the measures `I_k` are proved in the manuscript for the concrete chain,
before and independently of the fibre argument, and are used by the results of sec:spreading and
sec:clocks:

* lem:current-moments(i): every even moment of `I_k` is bounded uniformly in `k`;
* lem:measures-everywhere: `k ↦ I_k/ι` is weakly continuous.

`LChain.Regular X M` states both, with the bounds `M n` on the moments of order `2n`. For a
nearest-neighbour bond they hold with `M n = Kpz.Setting.Bond.momentConst M_h ι n`
(`Kpz.Setting.Bond.current_even_moment_bound`, `Kpz.Setting.Bond.continuous_IkP`).

* `Regular.continuous_integral`: `k ↦ ∫ f dI_k` is continuous for bounded continuous `f`.
* `Regular.measurable_I`: `k ↦ I_k` is measurable.
-/

noncomputable section

open Real MeasureTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace Kpz.LaxChain

variable {c : LConsts} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- lem:current-moments(i), with bounds `M n` on the moments of order `2n`, and the weak continuity
of `k ↦ I_k` (lem:measures-everywhere). -/
structure LChain.Regular (X : LChain c H) (M : ℕ → ℝ) : Prop where
  moment : ∀ (n : ℕ) (k : ℝ), Integrable (fun ω : ℝ => |ω| ^ (2 * n)) (X.I k) ∧
    (∫ ω : ℝ, |ω| ^ (2 * n) ∂(X.I k)) ≤ M n
  weak : ∃ ν : ℝ → ProbabilityMeasure ℝ, Continuous ν ∧
    ∀ k, X.I k = ENNReal.ofReal c.ι • (ν k : Measure ℝ)

lemma LChain.isFiniteMeasure_I (X : LChain c H) (k : ℝ) : IsFiniteMeasure (X.I k) :=
  ⟨by rw [X.I_univ k]; exact ENNReal.ofReal_lt_top⟩

lemma LChain.real_I_univ (X : LChain c H) (k : ℝ) : (X.I k).real univ = c.ι := by
  rw [Measure.real, X.I_univ k, ENNReal.toReal_ofReal c.ι_pos.le]

/-- `k ↦ ∫ f dI_k` is continuous for every bounded continuous `f`. -/
theorem LChain.Regular.continuous_integral {X : LChain c H} {M : ℕ → ℝ} (hR : X.Regular M)
    (f : ℝ →ᵇ ℝ) : Continuous fun k => ∫ ω, f ω ∂(X.I k) := by
  obtain ⟨ν, hν, hI⟩ := hR.weak
  have h1 : Continuous fun k => c.ι * ∫ ω, f ω ∂((ν k : ProbabilityMeasure ℝ) : Measure ℝ) :=
    continuous_const.mul (continuous_iff_continuousAt.2 fun k₀ =>
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (hν.tendsto k₀)) f)
  refine h1.congr fun k => ?_
  rw [hI k, integral_smul_measure, ENNReal.toReal_ofReal c.ι_pos.le, smul_eq_mul]

/-- `k ↦ I_k` is measurable. -/
theorem LChain.Regular.measurable_I {X : LChain c H} {M : ℕ → ℝ} (hR : X.Regular M) :
    Measurable X.I := by
  obtain ⟨ν, hc, hI⟩ := hR.weak
  have hν : Measurable fun k => (ν k : Measure ℝ) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq
      isPiSystem_isOpen
    intro s hs
    have h := lowerSemicontinuous_iff_le_liminf.mpr (fun k : ℝ =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hc.tendsto k) hs)
    exact h.measurable
  rw [show X.I = fun k => ENNReal.ofReal c.ι • (ν k : Measure ℝ) from funext hI]
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable fun k => ENNReal.ofReal c.ι * (ν k : Measure ℝ) s
  exact measurable_const.mul ((Measure.measurable_coe hs).comp hν)

end Kpz.LaxChain
