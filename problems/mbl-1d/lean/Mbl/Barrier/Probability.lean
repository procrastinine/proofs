module

public import Mbl.Barrier.Rounding
public import Mbl.Probability.QuasiCover

/-!
# The probability of exact rounding

Use one field to round every eligible approximate sign at once. The
test is imposed on the physical Hamiltonian, independently of how the
approximate signs depend on the fields.
-/

@[expose] public section
noncomputable section

namespace Mbl.Barrier

open Matrix Mbl.Probability Mbl.Probability.Packet Mbl.Memory Mbl.Grain
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Q T U : Matrix ι ι ℂ} {E : ι → ℝ} {w : ℝ} {x : ι → ℂ}

open MeasureTheory Function
open scoped ENNReal

/-- All trial involutions have the same output. No independence of the
trial sign from the measured coordinate is needed. -/
def Admits (H T : Matrix ι ι ℂ) (w : ℝ) : Prop :=
  ∃ S, ∀ Q : Matrix ι ι ℂ, Q.IsHermitian → Q*Q = 1 → ‖Q-T‖ ≤ 1/4 →
      ‖H*Q-Q*H‖ ≤ w/4 →
      Conserved H S w ∧ ‖S-Q‖ ≤ 33/w * ‖H*Q-Q*H‖

theorem admits (hH : H.IsHermitian) (hw : 0 < w) (hv : ¬ QuasiVisible H T w (1/4)) :
    Admits H T w :=
  ⟨rounded hH T, fun _ hQ hq hc hs =>
    ⟨rounded_conserved hH hw hv hq hc hs, rounded_error hH hw hv hQ hq hc hs⟩⟩

theorem affine_rounding (H T : Matrix ι ι ℂ) (h : ∀ s : ℝ, (H + (s : ℂ) • T).IsHermitian)
    {μ : Measure ℝ} {q : ℝ → ℝ≥0∞} (hμ : IntervalBound μ q) (hw : 0 < w) :
    μ {s : ℝ | ¬ Admits (H + (s : ℂ) • T) T w} ≤
      2 * (Tensor.diff T T).rank * q (64 * w) := by
  have hq := affine_quasi_measure_rank H T h hμ hw (by norm_num : (0:ℝ) < 1/4)
  rw [show 16*w/(1/4) = 64*w by ring] at hq
  refine le_trans ?_ hq
  refine measure_mono ?_
  intro s hs
  exact Classical.byContradiction fun hv => hs (admits (h s) hw hv)

theorem conditional_rounding {I : Type*} [Fintype I] [DecidableEq I]
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {i : I} {q : ℝ → ℝ≥0∞}
    (hi : ConditionalBound μ i q) {F : (I → ℝ) → Matrix ι ι ℂ}
    (hF : Continuous F) (h : ∀ x, (F x).IsHermitian)
    (hl : ∀ x t, F (update x i t) = F x + ((t - x i : ℝ) : ℂ) • T) (hw : 0 < w) :
    μ {x | ¬ Admits (F x) T w} ≤ 2 * (Fintype.card ι : ℝ≥0∞)^2 * q (64*w) := by
  have hq := hi.quasi_measure hF h hl hw (by norm_num : (0:ℝ) < 1/4)
  rw [show 16*w/(1/4) = 64*w by ring] at hq
  refine le_trans ?_ hq
  refine measure_mono ?_
  intro x hx
  exact Classical.byContradiction fun hv => hx (admits (h x) hw hv)

end Mbl.Barrier
