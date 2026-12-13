module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.Liouville

/-!
# The imaginary shifts on the logarithmic scale
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic.Dilation

open scoped Real


/-- The scalar factor associated with a possible real exponent. -/
def shift (b : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  f (z - π/2*Complex.I) - Complex.exp (-(b:ℂ)*π/2*Complex.I) * f z

def shifts (l : List ℝ) (f : ℂ → ℂ) := l.foldr shift f

/-- Only horizontal strips of finite width are used. -/
def Growth (f : ℂ → ℂ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.im| ≤ D →
    ‖f z‖ ≤ C * (Real.exp (-(3/4)*z.re) + Real.exp (9/10*z.re))

theorem shifts_cons (b : ℝ) (l : List ℝ) (f : ℂ → ℂ) :
    shifts (b :: l) f = shift b (shifts l f) := rfl

theorem shift_comm (a b : ℝ) (f : ℂ → ℂ) :
    shift a (shift b f) = shift b (shift a f) := by
  funext z
  simp only [shift]
  ring

end Quench.Potts.Three.Magnetic.Dilation
end
