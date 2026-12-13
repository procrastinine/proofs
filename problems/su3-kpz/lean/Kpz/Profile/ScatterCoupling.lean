import Kpz.Profile.ScatterSampleMatch
import Kpz.Profile.WaveRows

/-!
# A single distribution for the two signed lists

Every sampled mark specifies a height, a width and a rapidity. The
quantum list uses the integer row index obtained by rounding the
width. The classical list keeps the full width. Away from a measurable
set of unmatched marks, both lists either omit the mark or use the
same mark with the same sign.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Kpz.Profile.Scatter

structure CoupledDistribution (X : Type*) [MeasurableSpace X] {d : ℕ} [NeZero d]
    (Q : Matrix (Fin d) (Fin d) ℂ) (Ψ : ℝ → ℝ → ℝ → ℝ)
    (m : ℕ) (C N ε R x t : ℝ) where
  r : ℝ≥0
  ν : ProbabilityMeasure X
  a : X → ℕ
  l : X → RowLabel
  A : Set X
  B : Set X
  P : Set X
  W : Set X
  heights : Measurable a
  widths : Measurable (fun x => (l x).r)
  small : ∀ x, (l x).r ≤ 1
  band : ∀ x ∉ W, ε / 2 ≤ (l x).r ∧ (l x).r ≤ 3 * ε
  matched : ∀ x ∉ W, x ∈ A ↔ x ∈ B
  active : MeasurableSet B
  marks : MarkBounds r ν (fun x => (l x).v) W N R (C*((1+|x|+|t|)/ε)^m)
  classical_law : Ψ ε x t = ∫ s, classicalSample B P a l Q s ∂sampleLaw r ν
  lower : ∀ x, 1 ≤ a x
  upper : ∀ x, a x ≤ d
  sign : MeasurableSet P
  quantum : MeasurableSet A
  width_le : ∀ x ∈ A, (width N (l x):ℝ) ≤ N
  idx : X → RowIndex d × Bool
  index : Measurable idx
  idx_height : ∀ x ∈ A, (idx x).1.1.val + 1 = a x
  idx_width : ∀ x ∈ A, (idx x).1.2 + 1 = width N (l x)
  idx_sign : ∀ x ∈ A, (idx x).2 = true ↔ x ∈ P

end Kpz.Profile.Scatter
