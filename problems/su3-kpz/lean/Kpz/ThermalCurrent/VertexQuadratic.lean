import Kpz.Yangian.Ordering
import Kpz.Rows.Gate

/-!
# A quadratic gate for a sum of auxiliary spins

The matrices T preserve each irreducible summand. A second family J
is a vector under T and connects successive summands. We use the
auxiliary Casimir K to recognize operators preserving the summands,
so neither the gates nor their train identities depend on how a
direct sum is indexed.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

def cas (T : Fin N → Mat α) := ∑ a, T a * T a
def coupling (V : Rep G (Fin d)) (T : Fin N → Mat α) := ∑ a, T a ⊗ₖ V.T a
def shift (V : Rep G (Fin d)) (T : Fin N → Mat α) (h : ℝ) :=
  coupling V T + ((h:ℂ)/2) • 1
def width (s : ℕ) (h : ℝ) : ℝ := s + h/2

end Quadratic

/-- Algebraic data for a quadratic gate, before normalization.
Here h is half the adjoint Casimir in the long-root normalization. -/
structure Quadratic (V : Rep G (Fin d)) (α : Type) [Fintype α] [DecidableEq α]
    (s : ℕ) (h : ℝ) where
  T : Fin N → Mat α
  J : Fin N → Mat α
  pos : 0 < h
  hermT : ∀ a, (T a)ᴴ = T a
  hermJ : ∀ a, (J a)ᴴ = J a
  bracket : ∀ a b, adM (T a) (T b) = Complex.I • ∑ e, (G.f a b e : ℂ) • T e
  vector : ∀ a b, adM (T a) (J b) = Complex.I • ∑ e, (G.f a b e : ℂ) • J e
  connected : ∀ Z : Mat α, (∀ a, Commute Z (T a)) → (∀ a, Commute Z (J a)) →
    ∃ z : ℂ, Z = z • 1
  preserve : ∀ a, Commute (Quadratic.cas T) (T a)
  diagonal : ∀ a b, Commute (Quadratic.cas T) (adM (J a) (J b))
  anti : let W := Quadratic.shift V T h
         let Y := Quadratic.coupling V J
         W * Y + Y * W = 0
  square : let W := Quadratic.shift V T h
           let Y := Quadratic.coupling V J
           let b := Quadratic.width s h
           let δ := h/6
           Y^2 = (1/4:ℂ) • ((((b:ℂ)^2) • 1 - W^2) * (W^2 - ((δ:ℂ)^2) • 1))
  no_pair : ∀ Z : PairM α (Fin d), Commute (Quadratic.cas T ⊗ₖ (1 : Mat (Fin d))) Z →
    Quadratic.shift V T h * Z + Z * Quadratic.shift V T h = 0 → Z = 0

namespace Quadratic

variable (P : Quadratic V α s h)

abbrev K := cas P.T
abbrev X := coupling V P.T
abbrev W := shift V P.T h
abbrev Y := coupling V P.J
def c (s : ℕ) (h : ℝ) := ((width s h)^2 + (h/6)^2) / 4
def r (s : ℕ) (h u : ℝ) :=
  Real.sqrt (u^4 + 2 * c s h * u^2 + ((width s h)^2 - (h/6)^2)^2 / 16)

def L (u : ℝ) : PairM α (Fin d) :=
  (((u:ℂ)^2 + c s h) • 1 - (1/2:ℂ) • P.W^2) +
  Complex.I • ((u:ℂ) • P.W - P.Y)

end Quadratic
end Kpz.ThermalCurrent
