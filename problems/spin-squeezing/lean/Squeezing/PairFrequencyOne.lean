module

public import Squeezing.PairFrequencyGapped

@[expose] public section

/-!
# A one-sided frequency grid

With only positive frequencies the precession shifts no longer
cancel in opposite pairs. The quantity μ is the shift per spin.
When γ > 1 the continuum integral of the inverse frequency is
finite. Its normalization includes the actual density d/N so that
the correction can be resolved without a rate of convergence
assumption on the density.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One
open MeasureTheory Set

def mu (N : ℝ) (d : ℕ) (γ W g t : ℝ) :=
  shift N (freq d γ W) (fun _ => g) t

def center (N : ℝ) (d : ℕ) (γ W g : ℝ) :=
  g^2*(d:ℝ)/N * γ/((γ-1)*W)

def scale (γ W r g : ℝ) := r*g^2/W^γ

def lowIntegral (γ : ℝ) := ∫ v in Ioi (0:ℝ), v^(γ-2)*(1-Real.sinc v)

def highIntegral (γ : ℝ) := ∫ v in Ioi (0:ℝ), v^(γ-3)*Real.sin v

def velocity (γ x : ℝ) := (1-Real.sinc (x^(1/γ:ℝ))) / x^(1/γ:ℝ)

def oscillation (γ x : ℝ) := Real.sin (x^(1/γ:ℝ)) / (x^(1/γ:ℝ))^2

def harmonic (x : ℝ) := 1/(1+x)

def residual (x : ℝ) := velocity 1 x - harmonic x

def inverse (γ x : ℝ) := 1/x^(1/γ:ℝ)

end Squeezing.PairNoise.Frequency.One
