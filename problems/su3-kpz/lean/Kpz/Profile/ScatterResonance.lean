import Kpz.Profile.ScatterRecoverySites
import Kpz.Profile.ScatterRecover

/-!
# Saturation for two adjacent quadratic radii

When the sum of two Hermitian matrices of scalar square acts on
the columns of an operator by an involution, a unit difference of
radii forces the separate actions. Indeed, a weighted linear
combination has square zero on those columns.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace Kpz.Profile.Scatter.Recovery

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
  {X Y D : Matrix d d (Matrix ι ι ℂ)} {r : ℝ}

lemma weighted_square (hx : X * X = ((r : ℂ)+1)^2 • 1)
    (hy : Y * Y = (r : ℂ)^2 • 1) :
    let H := (r : ℂ) • X + ((r : ℂ)+1) • Y
    H * H = ((r : ℂ) * ((r : ℂ)+1)) • ((X+Y) * (X+Y) - 1) := by
  dsimp only
  simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_smul_comm, hx, hy]
  module

lemma saturated (hx : X * X = ((r : ℂ)+1)^2 • 1)
    (hy : Y * Y = (r : ℂ)^2 • 1) (hx' : Xᴴ = X) (hy' : Yᴴ = Y)
    (h : (X+Y) * (X+Y) * D = D) :
    ((r : ℂ) • X + ((r : ℂ)+1) • Y) * D = 0 := by
  let H := (r : ℂ) • X + ((r : ℂ)+1) • Y
  have hh : Hᴴ = H := by
    simp only [H, conjTranspose_add, conjTranspose_smul, hx', hy', Complex.star_def,
      Complex.conj_ofReal, map_add, map_one]
  have he : Hᴴ * H * D = 0 := by
    rw [hh, show H * H = _ from weighted_square hx hy, Matrix.smul_mul,
      Matrix.sub_mul, h, Matrix.one_mul, sub_self, smul_zero]
  apply flatten.injective
  rw [map_mul, map_zero]
  apply (Matrix.conjTranspose_mul_self_mul_eq_zero _ _).mp
  rw [flatten_adjoint, ← map_mul, ← map_mul]
  exact (congrArg flatten he).trans (map_zero _)

lemma skew_square (hd : Dᴴ = -D) (h : D * D = 0) : D = 0 := by
  apply flatten.injective
  rw [map_zero]
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [flatten_adjoint, hd, ← map_mul, Matrix.neg_mul, h, neg_zero, map_zero]

variable {M : Matrix (d × d) (d × d) (Matrix ι ι ℂ)}

lemma forced_actions (hx : X * X = ((r : ℂ)+1)^2 • 1)
    (hy : Y * Y = (r : ℂ)^2 • 1) (hx' : Xᴴ = X) (hy' : Yᴴ = Y)
    (hs : first (X+Y) * M = turn M) :
    first X * M = ((r : ℂ)+1) • turn M ∧ first Y * M = -((r : ℂ) • turn M) := by
  rw [first_add] at hs
  have h : (first X + first Y) * (first X + first Y) * M = M := by
    rw [Matrix.mul_assoc, hs, ← turn_mul, hs, turn_turn]
  have he := saturated (first_square hx) (first_square hy)
    (by rw [first_adj, hx']) (by rw [first_adj, hy']) h
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, add_smul, one_smul,
    ← add_assoc, ← smul_add, ← Matrix.add_mul, hs] at he
  have he' := eq_neg_of_add_eq_zero_right he
  refine ⟨?_, he'⟩
  rw [Matrix.add_mul, he'] at hs
  rw [eq_sub_of_add_eq hs, add_smul, one_smul, sub_neg_eq_add, add_comm]

lemma collapsed_defect (h₁ : first X * defect X Y = ((r : ℂ)+1) • turn (defect X Y))
    (h₂ : second Y * defect X Y = -((r : ℂ) • turn (defect X Y))) :
    defect X Y * defect X Y = 0 := by
  conv_lhs => lhs; rw [defect]
  rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h₂, h₁, Matrix.mul_neg,
    Matrix.mul_smul, Matrix.mul_smul, ← turn_mul, ← turn_mul, h₁, h₂, turn_smul]
  have hn : turn (-((r : ℂ) • turn (defect X Y))) = -((r : ℂ) • defect X Y) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rfl
  rw [hn, turn_turn, smul_neg, smul_smul, smul_smul, mul_comm, sub_self]

end Kpz.Profile.Scatter.Recovery
