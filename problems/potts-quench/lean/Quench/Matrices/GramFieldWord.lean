module

public import Quench.Potts.ColumnRatio
public import Quench.Potts.RingSubspace

/-!
# A transfer estimate for an arbitrary finite string of bounded marks
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Heat

open Potts
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}
  {m : ℕ} {F : ℝ} {U : Fin m → X → ℝ}

def fieldWord (A : Matrix X X ℝ) (U : Fin m → X → ℝ) :=
  ringProduct fun j => diagonal (U j) * A

def wordPair (A : Matrix X X ℝ) (U : Fin m → X → ℝ) (l : ℕ) :=
  trace (fieldWord A U * A^l) / trace (A^(m+l))

namespace Peak

variable (P : Peak A)

theorem normalized_sq (v : X → ℝ) :
    (P.normalized *ᵥ v) ⬝ᵥ (P.normalized *ᵥ v) ≤ v ⬝ᵥ v := by
  have he : P.normalizedᵀ = P.normalized := by rw [normalized,transpose_smul,P.gram.symmetric]
  have hh : 0 ≤ v ⬝ᵥ v := sum_nonneg fun _ _ => mul_self_nonneg _
  have h := P.contraction (x := v) (y := v) 2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sq_sqrt hh).symm.le (Real.sq_sqrt hh).symm.le
  rw [sq,← Matrix.mulVec_mulVec,Real.mul_self_sqrt hh,Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose,he] at h
  exact (le_abs_self _).trans h

theorem word_sq (h : ∀ j i, |U j i| ≤ F) (v : X → ℝ) :
    (fieldWord P.normalized U *ᵥ v) ⬝ᵥ (fieldWord P.normalized U *ᵥ v) ≤
      (F^m)^2 * (v ⬝ᵥ v) := by
  induction m with
  | zero => simp [fieldWord,ringProduct]
  | succ m ih =>
    let W := fieldWord P.normalized (fun j : Fin m => U j.succ)
    let y := W *ᵥ v
    let x := P.normalized *ᵥ y
    have he : fieldWord P.normalized U *ᵥ v = diagonal (U 0) *ᵥ x := by
      rw [fieldWord,ringProduct_succ,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      rfl
    rw [he,pow_succ' F,mul_pow,mul_assoc]
    have hh : y ⬝ᵥ y ≤ (F^m)^2 * (v ⬝ᵥ v) := ih (fun j => h j.succ)
    refine le_trans (b := F^2*(x ⬝ᵥ x)) ?_ (mul_le_mul_of_nonneg_left
      ((P.normalized_sq _).trans hh) (sq_nonneg _))
    rw [dotProduct,dotProduct,mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [Matrix.mulVec_diagonal]
    rw [← sq,mul_pow,← sq]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr ((h 0 i).trans (le_abs_self _))) (sq_nonneg _)

theorem word_form (hF : 0 ≤ F) (h : ∀ j i, |U j i| ≤ F) (i : X) :
    |P.vector i ⬝ᵥ (fieldWord P.normalized U *ᵥ P.vector i)| ≤ F^m := by
  have hh := P.word_sq h (P.vector i)
  rw [P.gram.norm,mul_one] at hh
  simpa only [pow_zero,one_mulVec,one_mul] using P.contraction 0 zero_le_one
    (pow_nonneg hF _) (x := P.vector i) (by simp) hh

include P in
theorem word_pair_normalized (U : Fin m → X → ℝ) (l : ℕ) :
    wordPair A U l = wordPair P.normalized U l := by
  unfold wordPair fieldWord
  conv_rhs =>
    simp only [normalized,Matrix.mul_smul,ringProduct_smul,prod_const,card_univ,
      Fintype.card_fin,smul_pow,Matrix.smul_mul,trace_smul,smul_eq_mul,← mul_assoc,
      ← pow_add,Nat.add_comm l m]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero P.high_pos.ne'))]

def wordMain (U : Fin m → X → ℝ) :=
  P.vector P.index ⬝ᵥ (fieldWord P.normalized U *ᵥ P.vector P.index)

theorem word_error (l : ℕ) (hF : 0 ≤ F) (h : ∀ j i, |U j i| ≤ F) :
    |wordPair A U l - P.wordMain U| ≤ 2 * traceRatio A l * F^m := by
  let W := fieldWord P.normalized U
  let d := trace (P.normalized^(m+l))
  let r := P.wordMain U
  let a := trace (W * P.normalized^l)
  have hd : 1 ≤ d := P.trace_lower _
  have he : |a-r| ≤ P.excess l * F^m := P.exterior W l (P.word_form hF h)
  have hc : |r*(d-1)| ≤ P.excess l * F^m := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hd),mul_comm,show d = _ from P.partition _,
      add_sub_cancel_left]
    exact mul_le_mul (P.excess_antitone (by omega)) (P.word_form hF h _) (abs_nonneg _)
      (P.excess_nonneg _)
  rw [P.word_pair_normalized]
  change |a/d-r| ≤ _
  have hd' := zero_lt_one.trans_le hd
  rw [div_sub' hd'.ne',abs_div,abs_of_pos hd',div_le_iff₀ hd']
  refine le_trans ?_ (le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg (by norm_num) (P.ratio_nonneg_trace _)) (pow_nonneg hF m)) hd)
  rw [show a-d*r = a-r-r*(d-1) by ring]
  refine (abs_sub _ _).trans ((add_le_add he hc).trans ?_)
  linarith [mul_le_mul_of_nonneg_right (P.excess_le_ratio l) (pow_nonneg hF m)]

end Peak

end Quench.Heat
end
