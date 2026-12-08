import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Labels of the irreducible representations of `SU(d)` and their alternants

As recalled in the paragraph before thm:mixture, irreducible representations of `SU(d)` are
labelled by `λ = (λ_1 ≥ … ≥ λ_{d-1} ≥ λ_d = 0)` (`IsLabel`), with dimension
`d_λ = Π_{i<j} (λ_i - λ_j + j - i)/(j - i)` (`weylDim`) and character
`χ_λ(diag(z_1, …, z_d)) = det(z_i^{λ_j + d - j}) / det(z_i^{d - j})`.  This file only fixes the
notation: the alternant `det(z_i^{λ_j + d - j})` (`alternant`) and the dimension.  That the
irreducible constituents of the representation in thm:mixture have these characters is
`Kpz.Mixture.exists_label`.

Indices are `0`-based: `λ_j + d - j` for `j = 1, …, d` is `λ_j + (d - 1 - j)` for
`j = 0, …, d-1`.
-/
noncomputable section
open Matrix
namespace Kpz.Mixture

variable {d : ℕ}

/-- `ℓ_j = λ_j + d - j` (proof of thm:mixture), with `0`-based `j`. -/
def shifted (lam : Fin d → ℕ) (j : Fin d) : ℕ := lam j + (d - 1 - j)

/-- The alternant `det(z_i^{λ_j + d - j})` (paragraph before thm:mixture). -/
def alternant (lam : Fin d → ℕ) (z : Fin d → ℂ) : ℂ :=
  det (Matrix.of fun i j => z i ^ shifted lam j)

/-- The product `d_λ = Π_{i<j} (λ_i - λ_j + j - i)/(j - i)` of Weyl's dimension formula
(paragraph before thm:mixture). -/
def weylDim (lam : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ((lam i : ℝ) - lam j + ((j : ℝ) - i)) / ((j : ℝ) - i)

/-- Labels of the irreducible representations of `SU(d)`: `λ_1 ≥ … ≥ λ_d = 0` (paragraph before
thm:mixture). -/
def IsLabel (lam : Fin d → ℕ) : Prop := Antitone lam ∧ ∀ i : Fin d, (i : ℕ) + 1 = d → lam i = 0

end Kpz.Mixture
