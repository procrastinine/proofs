module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The counting function at half filling
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

/-- Infinite-volume density per arrow site. -/
def density (x : ℝ) := 1/(2*cosh (π*x))

def cumulative (x : ℝ) := 1/4-arctan (exp (-π*x))/π

/-- The right-continuous counting staircase, centred at half filling. -/
def count (u : Fin n → ℝ) (x : ℝ) :=
  (∑ j, if u j ≤ x then (1:ℝ) else 0) - n/2

def discrepancy (u : Fin n → ℝ) (z : ℝ → ℝ) (x : ℝ) := z x - count u x

def deviation (u : Fin n → ℝ) (z : ℝ → ℝ) (c x : ℝ) := discrepancy u z x - c

def quantum (j : Fin n) := (j.val:ℝ) + 1/2 - n/2

/-- Analytic input for the finite-size estimate, independent of the twist. -/
structure CriticalKernel (ξ K R : ℝ → ℝ) (m : ℝ) : Prop where
  xi : Integrable ξ
  scattering : Integrable K
  evenK : Function.Even K
  dressed : ∀ x, density x + (∫ y, K (x-y) * density y) = ξ x
  smooth : Differentiable ℝ R
  evenR : Function.Even R
  resolvent : Integrable R
  mass : (∫ x, R x) = m
  derivative : Integrable (deriv R)
  moment : Integrable (fun x => x * deriv R x)

/-- Information about a filled branch needed at a single length and twist. -/
structure Filled (ξ K R : ℝ → ℝ) (u : Fin n → ℝ) (z : ℝ → ℝ) (c : ℝ) : Prop where
  ordered : StrictMono u
  root : ∀ j, z (u j) = quantum j + c
  bound : ∀ x, |deviation u z c x| ≤ 1/2
  tail : Integrable (discrepancy u z)
  phase : ∀ x, HasDerivAt z (2*(n:ℝ)*ξ x - ∑ j, K (x-u j)) x
  dressed : ∀ x, deriv z x = 2*(n:ℝ)*density x +
    ∫ y, deriv R (x-y) * discrepancy u z y

end Quench.Bethe
end
