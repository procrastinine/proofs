module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The Fourier weight for a fractional moment -/

@[expose] public section

noncomputable section

namespace Kpz.Transport

def weight (p k : ℝ) := |k| ^ (-1 - p)

theorem weight_nonneg (p k : ℝ) : 0 ≤ weight p k := Real.rpow_nonneg (abs_nonneg _) _

end Kpz.Transport
