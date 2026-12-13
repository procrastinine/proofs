module

public import Kpz.Profile.WaveSquareOrder
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# The circle representation of the square kernel

Fourier modes use the circle of period one with its probability measure.
The regular part of the Cauchy operator is specified by its matrix
elements. Its relation to the scalar kernel is written without a division,
so the formula applies on the diagonal as well.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

abbrev Point := AddCircle (1:ℝ)

abbrev law : Measure Point := @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩

abbrev Space := Lp ℂ 2 law

abbrev basis : HilbertBasis ℤ ℂ Space := @fourierBasis 1 ⟨zero_lt_one⟩

abbrev mode (i : ℤ) (x : Point) : ℂ := fourier i x

def entry (c : Point × Point → ℂ) (i j : ℤ) : ℂ :=
  ∫ x, ∫ y, conj (mode i x) * c (x,y) * mode j y ∂law ∂law

structure Regular (K : Op Space) (m : ℂ × ℂ → ℂ) (c : Point × Point → ℂ) : Prop where
  continuous : Continuous c
  formula : ∀ x y, (mode 1 y - mode 1 x) * c (x,y) =
    2 * mode 1 y * (m (mode 1 x,mode 1 y) - 1)
  matrix : ∀ i j : ℤ, ⟪basis i,K (basis j)⟫_ℂ = entry c i j

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

structure Representation (e : Basis G Space) (m : ℝ → ℂ × ℂ → ℂ) : Prop where
  shift : ∀ i : ℤ, e.Z (basis i) = basis (i+1)
  reversal : ∀ i : ℤ, e.J (basis i) = basis (-i-1)
  initial : ∀ i : ℤ, e.K 0 (basis i) = if 0 ≤ i then basis i else -(basis i)
  analytic : ∀ t : ℝ, 0 ≤ t →
    DifferentiableOn ℂ (m t) {p | p.1 ≠ 0 ∧ p.2 ≠ 0}
  correction : ∀ t : ℝ, 0 ≤ t → ∃ c, Regular (e.K t - e.K 0) (m t) c

end Kpz.Profile.UniformColour.Certificate.Square.Circle
