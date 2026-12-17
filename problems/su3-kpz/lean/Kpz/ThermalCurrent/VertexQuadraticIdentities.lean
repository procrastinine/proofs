import Kpz.ThermalCurrent.VertexQuadraticAmpliation
import Kpz.ThermalCurrent.VertexQuadraticQuartic

/-!
# From neighboring transitions to the quartic gate identities

After assembly there is no two-step raising term. The two remaining
terms have known restrictions to each summand, including the
bottom and top of the finite direct sum.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable {ι : ℕ → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

namespace Slices

variable (Q : Slices α ι s) (D : ∀ j, Mat (ι j)) (E F : ∀ j, Matrix (ι (j+1)) (ι j) ℂ)

open ShortRoot

lemma anti_up (he : ∀ j, D (j+1) * E j + E j * D j = 0) :
    Q.diag D * Q.up E + Q.up E * Q.diag D = 0 := by
  apply Q.ext_right
  intro j _
  rw [Matrix.add_mul,Matrix.mul_assoc,Q.up_put,← Matrix.mul_assoc,Q.diag_put,
    Matrix.mul_assoc,Matrix.mul_assoc (Q.up E),Q.diag_put,← Matrix.mul_assoc (Q.up E),
    Q.up_put,Matrix.mul_assoc _ (E j),← Matrix.mul_add,he,Matrix.mul_zero,Matrix.zero_mul]

lemma anti (hh : ∀ j, (D j)ᴴ = D j) (he : ∀ j, D (j+1) * E j + E j * D j = 0) :
    Q.diag D * Q.joined E + Q.joined E * Q.diag D = 0 := by
  have h₁ := Q.anti_up D E he
  have h₂ := congrArg Matrix.conjTranspose h₁
  rw [conjTranspose_add,conjTranspose_mul,conjTranspose_mul,Q.diag_herm _ hh,
    conjTranspose_zero] at h₂
  rw [joined,Matrix.add_mul,Matrix.mul_add]
  linear_combination (norm := module) h₁ + h₂

lemma up_square (he : ∀ j, E (j+1) * E j = 0) : Q.up E * Q.up E = 0 := by
  apply Q.ext_right
  intro j _
  rw [Matrix.mul_assoc,Q.up_put,← Matrix.mul_assoc,Q.up_put,Matrix.mul_assoc,
    he,Matrix.mul_zero,Matrix.zero_mul]

lemma joined_square (he : ∀ j, E (j+1) * E j = 0) :
    Q.joined E ^ 2 = (Q.up E)ᴴ * Q.up E + Q.up E * (Q.up E)ᴴ := by
  have h₂ := congrArg Matrix.conjTranspose (Q.up_square E he)
  rw [conjTranspose_mul,conjTranspose_zero] at h₂
  rw [joined,sq,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Q.up_square _ he,h₂]
  abel

lemma down_up (ht : E s = 0) (j : ℕ) (hj : j ≤ s) :
    (Q.up E)ᴴ * Q.up E * Q.put j = Q.put j * ((E j)ᴴ * E j) := by
  rw [Matrix.mul_assoc,Q.up_put,← Matrix.mul_assoc]
  rcases hj.eq_or_lt with rfl|hj
  · rw [ht,Matrix.mul_zero,Matrix.mul_zero,Matrix.mul_zero]
  rw [Q.down_put _ j hj,Matrix.mul_assoc]

lemma square (he : ∀ j, E (j+1) * E j = 0) (ht : E s = 0)
    (h₀ : (E 0)ᴴ * E 0 = quarticMatrix s h (D 0))
    (h₁ : ∀ j, j+1 ≤ s → (E (j+1))ᴴ * E (j+1) + E j * (E j)ᴴ =
      quarticMatrix s h (D (j+1))) :
    Q.joined E ^ 2 = quarticMatrix s h (Q.diag D) := by
  rw [Q.joined_square E he]
  apply Q.ext_right
  intro j hj
  rw [Matrix.add_mul,Q.down_up E ht _ hj,quartic_blocks s h (Q.diag_put D _)]
  cases j with
  | zero => rw [h₀,Matrix.mul_assoc (Q.up E),Q.down_zero,Matrix.mul_zero,add_zero]
  | succ j =>
    rw [Matrix.mul_assoc (Q.up E),Q.down_put _ j hj,← Matrix.mul_assoc (Q.up E),
      Q.up_put,Matrix.mul_assoc _ (E j),← Matrix.mul_add,h₁ j hj]

end Slices
end Quadratic
end Kpz.ThermalCurrent
