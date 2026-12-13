module

public import Quench.Rapidities.Smoothing
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Bare phases in units of one turn
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

/-- `a = 1/2` gives the bare momentum and `a = 1` the scattering phase.
The rapidity variable is rescaled so that the isotropic limit stays finite. -/
def phaseAngle (γ a x : ℝ) :=
  arctan (if γ = 0 then x/a else tanh (γ*x) * cos (γ*a) / sin (γ*a)) / π

def phaseDensity (γ a x : ℝ) :=
  if γ = 0 then rational a x
  else γ * sin (2*γ*a) / (π*(cosh (2*γ*x) - cos (2*γ*a)))

def counting (f t : ℝ → ℝ) (u : Fin n → ℝ) (x : ℝ) :=
  2*(n:ℝ)*f x - ∑ j, t (x-u j)

@[simp] theorem phaseAngle_zero (a x : ℝ) : phaseAngle 0 a x = arctan (x/a)/π := by
  simp [phaseAngle]

@[simp] theorem phaseDensity_zero (a : ℝ) : phaseDensity 0 a = rational a := by
  ext x
  simp [phaseDensity]

theorem counting_deriv {f t : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (ξ x) x) (ht : ∀ x, HasDerivAt t (K x) x)
    (u : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (counting f t u) (2*(n:ℝ)*ξ x - ∑ j, K (x-u j)) x := by
  refine ((hf x).const_mul _).sub ?_
  exact HasDerivAt.fun_sum (fun j _ => (ht (x-u j)).comp_sub_const x (u j))

end Quench.Bethe
end
