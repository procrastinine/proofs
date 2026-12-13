module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# A grid of opposite exchange frequencies

For each positive grid frequency there is a second pair with its
negative. The even functions below give both contributions at once.
The density is flat at γ = 1 and has cumulative weight proportional
to the γ-th power of frequency in general.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency

def freq (d : ℕ) (γ W : ℝ) (j : Fin d) :=
  W * (((j.val:ℝ)+1)/(d:ℝ))^(1/γ:ℝ)

def noise (J t : ℝ) :=
  if J = 0 then t^2/2 else (1-Real.cos (J*t))/J^2

def span (J t : ℝ) :=
  if J = 0 then t else min t (1/|J|)

def D (N : ℝ) (d : ℕ) (γ W g t : ℝ) :=
  2/N * ∑ j : Fin d, g^2 * noise (freq d γ W j) t

def R2 (N : ℝ) (d : ℕ) (γ W t : ℝ) :=
  1 + 2/N * ∑ j : Fin d, span (freq d γ W j) t ^ 2

end Squeezing.PairNoise.Frequency
