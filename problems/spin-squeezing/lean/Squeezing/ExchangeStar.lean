module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Response of a resonant exchange pair

The unperturbed frequency Ω gives one full period at unit time.
A longitudinal offset z changes both the frequency and the direction
of the effective two-level field. The odd response A accumulates the
induced precession up to time u. Its first three odd coefficients
determine the expansion of the measured sine signal.
-/

noncomputable section
namespace Squeezing.ExchangeStar

def Ω : ℝ := 2*Real.pi

def frequency (z : ℝ) := Real.sqrt (Ω^2+4*z^2)

def A (u z : ℝ) :=
  2*Ω*z/(Ω^2+4*z^2) * (u-Real.sin (u*frequency z)/frequency z)

def B₁ (u : ℝ) :=
  2/Ω * (u-Real.sin (Ω*u)/Ω)

def B₃ (u : ℝ) :=
  2/Ω^3 * (-4*u-2*u*Real.cos (Ω*u)+6*Real.sin (Ω*u)/Ω)

def B₅ (u : ℝ) :=
  1/Ω^5 * (32*u+28*u*Real.cos (Ω*u)+4*u^2*Ω*Real.sin (Ω*u)-60*Real.sin (Ω*u)/Ω)

def c (a ρ g u : ℝ) := a*u - ρ*g^2*B₁ u

def d (_a ρ g u : ℝ) := -ρ*g^4*B₃ u

def e (_a ρ g u : ℝ) := -ρ*g^6*B₅ u

def cubic (a ρ g u : ℝ) := d a ρ g u - c a ρ g u^3/6

def quintic (a ρ g u : ℝ) :=
  e a ρ g u - c a ρ g u^2*d a ρ g u/2 + c a ρ g u^5/120

def signal (a ρ g u y : ℝ) := Real.sin (a*u*y-ρ*g*A u (g*y))

theorem omega_pos : 0 < Ω := by unfold Ω; positivity

theorem frequency_pos (z : ℝ) : 0 < frequency z := by
  have := omega_pos
  unfold frequency
  positivity

end Squeezing.ExchangeStar
