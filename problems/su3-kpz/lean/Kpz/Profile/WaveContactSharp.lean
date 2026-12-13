import Kpz.Profile.WaveContactCovariance
import Kpz.Profile.ScatterEndpoint

/-!
# Sharp contraction with a traceless probe

For a covariant tensor, the traceless part of the site contributes
equally in every direction. Its total squared mass is the squared
mass of the tensor minus that of the scalar part.
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

open Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {Z R : Tensor ι d} {J : ℝ}


variable {A B S : Tensor ι d} {q : Matrix (Fin d) (Fin d) ℂ}

private lemma weighted (q : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) (x y : ℂ) :
    (∑ m, ∑ n, q m n * ((if n=j ∧ i=m then x else 0) +
      (if i=j ∧ n=m then y else 0))) = q i j * x + if i=j then trace q * y else 0 := by
  rw [show trace q = ∑ i, q i i from rfl,sum_mul]
  by_cases hi : i=j <;> simp [hi,mul_add,sum_add_distrib,ite_and]

lemma indexed_contract (h : Brackets S A) (g : Brackets S B) (ht : trace q = 0)
    (i j : Fin d) :
    (d:ℂ)*((d:ℂ)^2-1)*trace (A i j * contract q B) =
      q i j * (d*trace (trace (A*B))-trace (trace A*trace B)) := by
  simp only [contract,trace_sum,Matrix.mul_smul,trace_smul,smul_eq_mul,
    Finset.mul_sum]
  simp_rw [mul_left_comm ((d:ℂ)*((d:ℂ)^2-1)) (q _ _),indexed_pair h g]
  rw [weighted,ht,zero_mul,ite_self,add_zero]

lemma trace_contract (h : Brackets S A) (g : Brackets S B) (ht : trace q = 0)
    (p : Matrix (Fin d) (Fin d) ℂ) :
    (d:ℂ)*((d:ℂ)^2-1)*trace (contract p A * contract q B) =
      trace (p*q) * (d*trace (trace (A*B))-trace (trace A*trace B)) := by
  rw [show contract p A = ∑ i, ∑ j, p i j • A j i from rfl]
  simp only [Matrix.sum_mul,trace_sum,Matrix.smul_mul,trace_smul,smul_eq_mul,Finset.mul_sum]
  simp_rw [mul_left_comm ((d:ℂ)*((d:ℂ)^2-1)) (p _ _),indexed_contract h g ht]
  rw [show trace (p*q) = ∑ i, ∑ j, p i j * q j i from rfl]
  simp only [sum_mul,mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
lemma contract_adjoint (A : Tensor ι d) (q : Matrix (Fin d) (Fin d) ℂ) :
    (contract q A)ᴴ = contract qᴴ Aᴴ := by
  simp only [contract,conjTranspose_sum,conjTranspose_smul,conjTranspose_apply,
    Matrix.star_eq_conjTranspose]
  rw [sum_comm]

variable [Nonempty ι] [NeZero d]

theorem contraction_identity (h : Brackets S A) (hs : Sᴴ = S)
    (ht : trace q = 0) (hq : trace (qᴴ*q) = d) :
    ((d:ℝ)^2-1)*hn (contract q A)^2 =
      d * hn (flatten A)^2 - hn (trace A)^2 := by
  have he := trace_contract (adjoint_brackets h hs) h ht qᴴ
  rw [← contract_adjoint,hq,trace_star] at he
  have hv := mul_left_cancel₀ (show (d:ℂ) ≠ 0 by exact_mod_cast NeZero.ne d)
    ((mul_assoc _ _ _).symm.trans he)
  simpa only [← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.sub_re,trace_gram,← hn_sq] using congrArg Complex.re hv

theorem contraction_sharp (h : Brackets S A) (hs : Sᴴ = S) (hd : 2 ≤ d)
    (ht : trace q = 0) (hq : trace (qᴴ*q) = d) :
    normalizedHS (contract q A)^2 ≤ (d:ℝ)^2 / ((d:ℝ)^2-1) * normalizedHS (flatten A)^2 := by
  have hp : 0 < (d:ℝ)^2-1 := by nlinarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  have he := contraction_identity h hs ht hq
  rw [normalizedHS,normalizedHS,div_pow,div_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp
  linarith only [he,sq_nonneg (hn (trace A))]

theorem contraction_traceless (h : Brackets S A) (hs : Sᴴ = S) (hd : 2 ≤ d)
    (ht : trace q = 0) (hq : trace (qᴴ*q) = d) (ha : trace A = 0) :
    normalizedHS (contract q A)^2 = (d:ℝ)^2 / ((d:ℝ)^2-1) * normalizedHS (flatten A)^2 := by
  have hp : 0 < (d:ℝ)^2-1 := by nlinarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  have he := contraction_identity h hs ht hq
  have h₀ : hn (trace A)^2 = 0 := by rw [hn_sq,ha,conjTranspose_zero,Matrix.zero_mul,trace_zero,Complex.zero_re]
  rw [h₀,sub_zero] at he
  rw [normalizedHS,normalizedHS,div_pow,div_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp
  linarith only [he]

end Kpz.Profile.Scatter.Ward
