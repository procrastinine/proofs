module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The scale of time at a specified momentum

When the momentum is multiplied by a positive factor, the corresponding
time variable scales by its three-halves power. Both signs of momentum
give the same time.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.UniformColour

def time (p : ℝ) := |p|^(3/2:ℝ)

lemma time_continuous : Continuous time :=
  continuous_abs.rpow_const (fun _ => .inr (by norm_num))

end Kpz.Profile.UniformColour
