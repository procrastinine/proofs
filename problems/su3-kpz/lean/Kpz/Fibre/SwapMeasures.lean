import Kpz.Inputs.Fourier
import Kpz.Fibre.ChargeWave

/-!
# The spectral measures `μ^B_k`, `S_k`, `I_k` (lem:measures-everywhere, def:SI)

Inputs: Bochner's theorem on `ℝ` (`Kpz.Inputs.bochner`) and Lévy's continuity theorem for
probability measures on `ℝ` (`Kpz.Inputs.levy`), both in `Kpz/Inputs/Fourier.lean`.

`muB B k` is the finite measure with characteristic function `t ↦ φ^{B,B}_k(t)`
(`charFun_muB`, lem:measures-everywhere); it is unique by Mathlib's
`MeasureTheory.Measure.ext_of_charFun`.  `Sk q k = μ^e_k`, `Ik q k = μ^𝗑_k` (def:SI).

* `Sk_prob` (`S_k(ℝ) = 1`), `Ik_univ` (`I_k(ℝ) = 2`), `Sk_fourier`
  (`∫ cos(ωt) dS_k = Σ_x cos(kx) c_t(x)`): lem:ward, first part;
* `continuous_SkP`, `continuous_IkP`: weak continuity in `k` (lem:measures-everywhere);
* `Ik_extend`: an a.e. bound on an open set holds for every `k` (field `extend`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Filter Topology MeasureTheory Kpz.Lax
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Fibre

open Kpz.CurrentBound Kpz.Inputs Kpz.Rows Kpz.Setting

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-! ### The measure of a positive definite function -/

open Classical in
/-- The finite measure with characteristic function `φ`, if there is one (else `0`). -/
def bochnerMeasure (φ : ℝ → ℂ) : Measure ℝ :=
  if h : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t : ℝ, charFun μ t = φ t then h.choose else 0

instance isFiniteMeasure_bochnerMeasure (φ : ℝ → ℂ) : IsFiniteMeasure (bochnerMeasure φ) := by
  unfold bochnerMeasure
  split_ifs with h
  · exact h.choose_spec.1
  · infer_instance

lemma charFun_bochnerMeasure {φ : ℝ → ℂ} (hc : Continuous φ)
    (hp : IsPosDef φ) (t : ℝ) : charFun (bochnerMeasure φ) t = φ t := by
  have h := Kpz.Inputs.bochner φ hc hp
  unfold bochnerMeasure
  rw [dif_pos h]
  exact h.choose_spec.2 t

variable {A B : Setting.Hs d}

lemma charFun_smul' (c : ℝ≥0∞) (μ : Measure ℝ) (t : ℝ) :
    charFun (c • μ) t = (c.toReal : ℂ) * charFun μ t := by
  rw [charFun_apply_real, charFun_apply_real, integral_smul_measure, Complex.real_smul]

/-- Weak continuity from pointwise continuity of characteristic functions (Lévy). -/
lemma continuous_probMeasure_of_charFun (P : ℝ → ProbabilityMeasure ℝ)
    (h : ∀ t : ℝ, Continuous fun k => charFun (P k : Measure ℝ) t) : Continuous P := by
  rw [continuous_iff_seqContinuous]
  intro x k hx
  exact Kpz.Inputs.levy (P ∘ x) (P k) (fun t => ((h t).tendsto k).comp hx)

end Kpz.Fibre
