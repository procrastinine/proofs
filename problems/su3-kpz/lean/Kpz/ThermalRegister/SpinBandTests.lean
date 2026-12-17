import Kpz.ThermalRegister.SpinCompression

/-!
# Polynomial tests for the two outer bands

The negative band captures all vectors with small residual at
eigenvalue minus the width. A quadratic form tests the positive
band from below. These inequalities require no simplicity of the
eigenvalues in the bands.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable {β I : Type} [Fintype β] [DecidableEq β] [Fintype I]
  {B : Rep S.𝔤 β} (P : PairSpectrum A B I)

variable {s D : ℝ} (g : I → ℤ)
  (h₀ : ∀ i, -1 ≤ g i ∧ g i ≤ 1)
  (h₂ : ∀ j, |P.x j - (g j:ℝ)*s| ≤ D)
  (hd : 0 ≤ D) (hs : 4*D ≤ s)

lemma band_invariant (j : ℤ) (b : Fin N) :
    Commute (band P g j) (siteL A b + siteR B b) := P.op_inv _ b

lemma ip_blocks (U V : PairM α β) :
    ∑ j, ip (P.P j * U) (P.P j * V) = ip U V := by
  simp_rw [ip_left (P.P _) U _,P.herm,← Matrix.mul_assoc (P.P _) (P.P _) _,P.idem]
  rw [← ip_sum',← Finset.sum_mul,P.complete,Matrix.one_mul]

def testMatrix (A : Rep S.𝔤 α) (B : Rep S.𝔤 β) (s : ℝ) :=
  pairX A B * pairX A B + (s:ℂ) • pairX A B

lemma test_block (s : ℝ) (U : PairM α β) (i : I) :
    ip (P.P i * U) (P.P i * (testMatrix A B s * U)) =
      ((P.x i)^2+s*P.x i)*hn (P.P i * U)^2 := by
  rw [← Matrix.mul_assoc,testMatrix,mul_add,← Matrix.mul_assoc,P.eig_left,
    smul_mul_assoc,P.eig_left,mul_smul_comm,P.eig_left,smul_smul,smul_smul,
    ← add_smul,smul_mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_add,ip_scale',ip_self,sq (P.x i)]

include h₀ h₂ hd hs

lemma test_coefficient (i : I) :
    (P.x i)^2 + s*P.x i ≤ (if g i = 1 then 2*s^2 else 0) + 4*D*s := by
  have he := abs_le.mp (h₂ i)
  have hd' : 0 ≤ s := by linarith
  have ht := h₀ i
  rcases (show g i = -1 ∨ g i = 0 ∨ g i = 1 by omega) with hi | hi | hi
  · rw [hi,Int.cast_neg,Int.cast_one] at he
    rw [ite_eq_right (by omega)]
    nlinarith [(show 0 ≤ (D-(P.x i+s))*(D+(P.x i+s)) by
      apply mul_nonneg <;> linarith)]
  · rw [hi,Int.cast_zero] at he
    rw [ite_eq_right (by omega)]
    nlinarith [(show 0 ≤ (D-P.x i)*(D+P.x i) by apply mul_nonneg <;> linarith)]
  rw [hi,Int.cast_one] at he
  rw [ite_eq_left hi]
  nlinarith [(show 0 ≤ (D-(P.x i-s))*(D+(P.x i-s)) by apply mul_nonneg <;> linarith)]

theorem positive_test (U : PairM α β) :
    ip U (testMatrix A B s * U) ≤
      2*s^2 * hn (band P g 1 * U)^2 + 4*D*s * hn U^2 := by
  rw [← ip_blocks P,← sum_left P (band P g 1 * U),← sum_left P U,
    Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [test_block,← Matrix.mul_assoc,band_left]
  have ht := mul_le_mul_of_nonneg_right (test_coefficient P g h₀ h₂ hd hs i)
    (sq_nonneg (hn (P.P i * U)))
  by_cases h : g i = 1
  · rw [ite_eq_left h]
    simpa only [ite_eq_left h,add_mul] using ht
  rw [ite_eq_right h,Matrix.zero_mul,show hn (0:PairM α β) = 0 by simp [hn],zero_pow
    two_ne_zero,mul_zero,zero_add]
  simpa only [ite_eq_right h,zero_add] using ht

theorem negative_test (U : PairM α β) :
    s^2 * hn (U - band P g (-1) * U)^2 ≤
      4 * hn (pairX A B * U + (s:ℂ) • U)^2 := by
  rw [← sum_left P,← sum_left P (pairX A B * U + _),Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sub,← Matrix.mul_assoc,band_left,mul_add,← Matrix.mul_assoc,P.eig_left,
    smul_mul_assoc,mul_smul_comm,← add_smul,← Complex.ofReal_add,hn_smul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  by_cases hi : g i = -1
  · rw [ite_eq_left hi,sub_self,show hn (0:PairM α β) = 0 by simp [hn]]
    simpa only [zero_pow two_ne_zero,mul_zero] using
      (show 0 ≤ 4*((P.x i+s)^2*hn (P.P i * U)^2) by positivity)
  rw [ite_eq_right hi,Matrix.zero_mul,sub_zero,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have he := abs_le.mp (h₂ i)
  have ht := h₀ i
  have hx : s ≤ 2 * (P.x i+s) := by
    rcases (show g i = 0 ∨ g i = 1 by omega) with h | h
    · rw [h,Int.cast_zero] at he
      linarith
    rw [h,Int.cast_one] at he
    linarith
  simpa only [mul_pow,show (2:ℝ)^2 = 4 by norm_num] using
    pow_le_pow_left₀ (show 0 ≤ s by linarith) hx 2

end Casimir

end Kpz.ThermalRegister
