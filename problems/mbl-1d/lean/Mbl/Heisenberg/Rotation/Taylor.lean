module

public import Mbl.Heisenberg.Rotation.Polynomial
public import Mbl.Heisenberg.Locality.Exponential

/-!
# Remainder of one unitary conjugation

Conjugate the Taylor polynomial back along the unitary path. In its
derivative only the last iterated commutator survives, so even an
unbounded diagonal term can be treated through its first commutator.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Mbl.Memory NormedSpace
open scoped Matrix.Norms.L2Operator

variable {Λ J : Finset ℤ} {S D X L : Op Λ}

def rotate (S : Op Λ) : Op Λ := exp (-S)

lemma exp_unitary (hS : star S = -S) (t : ℝ) :
    exp (t • S) ∈ unitary (Op Λ) := by
  let : NormedAlgebra ℚ (Op Λ) := NormedAlgebra.restrictScalars ℚ ℂ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, star_trivial, hS, smul_neg]

lemma rotate_unitary (hS : star S = -S) : rotate S ∈ unitary (Op Λ) := by
  simpa [rotate] using exp_unitary hS (-1)

lemma rotate_supported (hS : Supported J S) : Supported J (rotate S) := by
  have hn : Supported J (-S) := by simpa using (Supported.zero (S := J)).sub hS
  exact hn.exp

lemma rotate_commute (hS : Commute S D) : Commute (rotate S) D :=
  hS.neg_left.exp_left

private lemma unit_time {f g : ℝ → Op Λ} {c : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖g t‖ ≤ c) :
    ‖f 1 - f 0‖ ≤ c := by
  simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hb (convex_Icc _ _)
    (Set.left_mem_Icc.mpr (zero_le_one' ℝ)) (Set.right_mem_Icc.mpr (zero_le_one' ℝ))

lemma rotate_norm (hS : star S = -S) : ‖rotate S - 1‖ ≤ ‖S‖ := by
  have hh : star (-S) = -(-S) := by rw [star_neg,hS]
  have hb (t : ℝ) (_ : t ∈ Set.Icc (0:ℝ) 1) : ‖exp (t • -S) * -S‖ ≤ ‖S‖ := by
    rw [CStarRing.norm_mem_unitary_mul _ (exp_unitary hh t),norm_neg]
  simpa [rotate] using unit_time (hasDerivAt_exp_smul_const (-S)) hb

def taylor (S A : Op Λ) : ℕ → ℝ → Op Λ
  | 0, _ => A
  | n+1, t => taylor S A n t + (t^(n+1) / ((n+1).factorial:ℝ)) • iterAd S A (n+1)

@[simp] lemma taylor_zero (S A : Op Λ) (n : ℕ) : taylor S A n 0 = A := by
  induction n <;> simp_all [taylor]

lemma bracket_add (S A B : Op Λ) : bracket S (A+B) = bracket S A + bracket S B := by
  unfold bracket
  noncomm_ring

lemma bracket_smul (S A : Op Λ) (c : ℝ) : bracket S (c • A) = c • bracket S A := by
  simp only [bracket, mul_smul_comm, smul_mul_assoc,smul_sub]

private lemma mono_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x^(n+1) / ((n+1).factorial:ℝ)) (t^n / (n.factorial:ℝ)) t := by
  have hn : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  convert (((hasDerivAt_id' t).pow (n+1)).div_const ((n+1).factorial:ℝ)) using 1
  simp only [Nat.add_sub_cancel,mul_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

lemma taylor_deriv (S A : Op Λ) (n : ℕ) (t : ℝ) :
    HasDerivAt (taylor S A n)
      (bracket S (taylor S A n t) - (t^n / (n.factorial:ℝ)) • iterAd S A (n+1)) t := by
  induction n with
  | zero =>
    simpa [taylor,iterAd] using hasDerivAt_const t A
  | succ n ih =>
    rw [show taylor S A (n+1) = (fun t => taylor S A n t +
      (t^(n+1) / ((n+1).factorial:ℝ)) • iterAd S A (n+1)) by funext t; rw [taylor]]
    convert ih.add ((mono_deriv n t).smul_const (iterAd S A (n+1))) using 1
    rw [bracket_add,bracket_smul,← iterAd]
    abel

lemma bracket_norm (A B : Op Λ) : ‖bracket A B‖ ≤ 2*‖A‖*‖B‖ := by
  exact (norm_sub_le _ _).trans (by nlinarith [norm_mul_le A B, norm_mul_le B A])

lemma iterAd_norm (S A : Op Λ) (n : ℕ) :
    ‖iterAd S A n‖ ≤ (2*‖S‖)^n * ‖A‖ := by
  induction n with
  | zero => simp [iterAd]
  | succ n ih =>
    rw [iterAd,pow_succ',mul_assoc]
    exact (bracket_norm _ _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

private lemma conjugated_deriv (A : Op Λ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • -S) * taylor S A n u * exp (u • S))
      (exp (t • -S) * (-((t^n / (n.factorial:ℝ)) • iterAd S A (n+1))) * exp (t • S)) t := by
  have hl := hasDerivAt_exp_smul_const (-S) t
  have hr := hasDerivAt_exp_smul_const' S t
  convert ((hl.mul (taylor_deriv S A n t)).mul hr) using 1
  simp only [Pi.mul_apply,bracket]
  noncomm_ring

theorem taylor_error (hS : star S = -S) (A : Op Λ) (n : ℕ) :
    ‖coords (rotate S) A - taylor S A n 1‖ ≤ ‖iterAd S A (n+1)‖ := by
  have hu := rotate_unitary hS
  have hh : star (-S) = -(-S) := by rw [star_neg,hS]
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖exp (t • -S) * (-((t^n / (n.factorial:ℝ)) • iterAd S A (n+1))) * exp (t • S)‖ ≤
        ‖iterAd S A (n+1)‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ (exp_unitary hS t),
      CStarRing.norm_mem_unitary_mul _ (exp_unitary hh t),norm_neg,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pow_nonneg ht.1 _) (by positivity))]
    have hf : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀
      ((pow_le_one₀ ht.1 ht.2).trans hf) (by positivity))
  have he := unit_time (conjugated_deriv (S := S) A n) hb
  rw [← coords_norm (Unitary.star_mem hu),coords_sub,coords_inv hu,norm_sub_rev]
  simp only [coords,rotate,star_exp,star_neg,hS,neg_neg]
  simpa only [one_smul,zero_smul,exp_zero,taylor_zero,one_mul,mul_one] using he

end Mbl.Heisenberg.Rotation

