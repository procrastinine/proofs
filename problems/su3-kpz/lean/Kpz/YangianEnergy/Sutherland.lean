import Kpz.YangianEnergy.Check

/-!
# Checked Sutherland equation

The same permutation of three sites occurs in all four products
of the differentiated Yang--Baxter equation. Cancelling it turns
the relation into one between adjacent pairs, both equal to the
identity at zero rapidity.
-/

noncomputable section

open Matrix Kpz.LaxFamily
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian

section Permutation

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma swap_first (M : PairM κ κ) :
    emb13 M * (emb12 swapM : TripleM κ κ κ) = emb12 swapM * emb23 M := by
  ext ⟨i,j,k⟩ ⟨i',j',k'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, emb12_apply, emb13_apply, emb23_apply,
    swapM, of_apply, ite_and, ite_mul, mul_ite, mul_zero, zero_mul, one_mul, mul_one]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

def cycle3 (κ : Type*) [Fintype κ] [DecidableEq κ] : TripleM κ κ κ :=
  emb12 swapM * emb23 swapM

lemma cycle3_move (H : PairM κ κ) : emb23 H * cycle3 κ = cycle3 κ * emb12 H := by
  have hm : emb23 H * (emb12 swapM : TripleM κ κ κ) = emb12 swapM * emb13 H := by
    have he := congrArg ((emb12 swapM : TripleM κ κ κ) * ·) (swap_first H)
    rw [← mul_assoc, ← mul_assoc, ← emb12_mul, swapM_mul_swapM, emb12_one, one_mul] at he
    rw [← he, mul_assoc, ← emb12_mul, swapM_mul_swapM, emb12_one, mul_one]
  rw [cycle3, ← mul_assoc, hm, mul_assoc, swap_reverse, mul_assoc]

lemma cycle3_product (M B : PairM κ κ) :
    emb13 M * (emb12 B : TripleM κ κ κ) =
    cycle3 κ * (emb23 (swapM * M) * emb12 (swapM * B)) := by
  have he : cycle3 κ * emb23 (swapM * M) = emb13 M * emb12 swapM := by
    rw [cycle3, mul_assoc, ← emb23_mul, ← mul_assoc, swapM_mul_swapM, one_mul, swap_first]
  rw [← mul_assoc (cycle3 κ), he, mul_assoc, ← emb12_mul, ← mul_assoc swapM swapM B,
    swapM_mul_swapM, one_mul]

lemma cycle3_injective : Function.Injective ((cycle3 κ) * ·) := by
  intro X Y h
  have he := congrArg (fun Z => (emb23 swapM : TripleM κ κ κ) * (emb12 swapM * Z)) h
  simpa only [cycle3, ← mul_assoc, ← emb12_mul, swapM_mul_swapM, emb12_one, mul_one,
    ← emb23_mul, emb23_one, one_mul] using he

end Permutation

namespace RationalSquare

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] (Q : RationalSquare V)

abbrev check12 := Q.checked (emb12Hom (Fin d) (Fin d) (Fin d))
abbrev check23 := Q.checked (emb23Hom (Fin d) (Fin d) (Fin d))

theorem checked_sutherland (u : ℝ) :
    Complex.I • (emb12 Q.h8 * (Q.check23 u * Q.check12 u) -
      (Q.check23 u * Q.check12 u) * emb23 Q.h8) =
    deriv Q.check23 u * Q.check12 u - Q.check23 u * deriv Q.check12 u := by
  have he : Complex.I • adM (emb23 Q.h8) (emb13 (Q.R u) * emb12 (Q.R u)) =
      emb13 (deriv Q.R u) * emb12 (Q.R u) - emb13 (Q.R u) * emb12 (deriv Q.R u) :=
    physical_sutherland Q.labels Q.symmetric Q.labels u
  rw [ad_apply, cycle3_product, cycle3_product, cycle3_product, ← mul_assoc, cycle3_move,
    mul_assoc, mul_assoc (cycle3 _), ← mul_sub, ← mul_smul_comm, ← mul_sub] at he
  unfold check12 check23
  rw [Q.checked_deriv, Q.checked_deriv]
  exact cycle3_injective he

end RationalSquare

end Kpz.Yangian
