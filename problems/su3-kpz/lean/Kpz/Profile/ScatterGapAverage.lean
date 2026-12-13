import Kpz.Profile.ScatterGapMass
import Kpz.Profile.WaveLagChannel
import Kpz.Rows.GateColumn

/-!
# The one-step loss of the averaged channel

Averaging a vector with a unitary image loses one quarter of the
squared distance between them. Orthogonal projection by the site
trace can only increase that loss. For the register channel this
bounds every commutator with a physical block of the gate.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Profile.Scatter.Gap

open Casimir Cut

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]

lemma flatten_trace (A : Tensor ι d) :
    trace (flatten A) = ∑ i, trace (A i i) := by
  simp only [trace, diag_apply, Fintype.sum_prod_type, flatten_apply]
  rw [sum_comm]

lemma flatten_energy (A : Tensor ι d) : hn (flatten A)^2 = mass A := by
  rw [hn_sq, flatten_adjoint, ← map_mul, flatten_trace, mass]
  simp only [Matrix.mul_apply, trace_sum, Complex.re_sum, hn_sq]
  rw [sum_comm]
  rfl

lemma block_energy (A : Matrix (ι × Fin d) (ι × Fin d) ℂ) (i j : Fin d) :
    hn (blkM A i j)^2 ≤ hn A^2 := by
  have h := entry_sq_le (flatten.symm A) (i,j)
  rw [← flatten_energy, AlgEquiv.apply_symm_apply] at h
  exact h

lemma average_loss (X Y : Matrix ι ι ℂ) (h : hn Y = hn X) :
    4 * hn ((1/2:ℂ) • (X+Y))^2 + hn (Y-X)^2 = 4 * hn X^2 := by
  have h₁ : hn (X+Y)^2 + hn (Y-X)^2 = 4 * hn X^2 := by
    rw [add_comm X Y, ← sub_neg_eq_add Y X, hn_sub_sq, hn_sub_sq,
      conjTranspose_neg, Matrix.neg_mul, trace_neg, Complex.neg_re, hn_neg, h]
    ring
  rw [hn_smul, norm_div, norm_one, show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [h₁]

variable (G : Gate ι d)

lemma average_formula (X : Matrix ι ι ℂ) :
    averageChannel G X = ptrS ((1/2:ℂ) •
      (auxHom ι (Fin d) X + G.Rᴴ * auxHom ι (Fin d) X * G.R)) := by
  rw [averageChannel, Gate.Phi, map_one, Matrix.one_mul, Matrix.mul_one,
    ptrS_smul, ptrS_add, ptrS_auxHom]

lemma commutator_loss (X : Matrix ι ι ℂ) :
    hn (adM G.R (auxHom ι (Fin d) X))^2 ≤
      4 * d * (hn X^2 - hn (averageChannel G X)^2) := by
  let A := auxHom ι (Fin d) X
  let B := G.Rᴴ * A * G.R
  let Z := (1/2:ℂ) • (A + B)
  have hB : hn B = hn A := by
    rw [show B = _ from rfl, hn_mul_unitary_right G.unit_right, hn_mul_unitary_left G.unit_right]
  have h₁ : hn (B-A) = hn (adM G.R A) := by
    have he : B - A = -(G.Rᴴ * adM G.R A) := by
      rw [adM_apply'', Matrix.mul_sub, ← Matrix.mul_assoc, G.unit_left, Matrix.one_mul, neg_sub,
        ← Matrix.mul_assoc]
    rw [he, hn_neg, hn_mul_unitary_left G.unit_right]
  have h₂ : 4 * hn Z ^ 2 + hn (adM G.R A)^2 = 4 * d * hn X^2 := by
    rw [← h₁, show Z = _ from rfl, average_loss A B hB]
    unfold A
    rw [hn_auxHom, Fintype.card_fin, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
  have h₃ := pow_le_pow_left₀ (hn_nonneg _) (hn_ptr_le (SU1 ι d) SU1_star Z) 2
  rw [SU1_ptr, hn_auxHom, Fintype.card_fin, mul_pow, Real.sq_sqrt (by positivity),
    show ptrS Z = averageChannel G X from (average_formula G X).symm] at h₃
  change hn (adM G.R A)^2 ≤ _
  linarith only [h₂,h₃]

lemma loss_nonneg (X : Matrix ι ι ℂ) : 0 ≤ hn X^2 - hn (averageChannel G X)^2 := by
  have h := (sq_nonneg _).trans (commutator_loss G X)
  exact nonneg_of_mul_nonneg_right h (mul_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos d)))

abbrev gateTensor := flatten.symm G.R

lemma comm_block (X : Matrix ι ι ℂ) (i j : Fin d) :
    adM (gateTensor G i j) X = blkM (adM G.R (auxHom ι (Fin d) X)) i j := by
  rw [adM_apply'' G.R, auxHom_apply]
  change _ = blkM (G.R * (X ⊗ₖ 1)) i j - blkM ((X ⊗ₖ 1) * G.R) i j
  rw [blkM_mul_kron, blkM_kron_mul]
  rfl

end Kpz.Profile.Scatter.Gap
