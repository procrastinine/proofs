import Kpz.YangianCorrected.SubstitutionProduct
import Kpz.YangianCorrected.FundamentalUnitary

/-!
# Reflection of a shifted doublet

Adjoints of the specialized series take the shift to minus its complex
conjugate. This is the reversal of the list of shifts used in fusion.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
open Finset PowerSeries
namespace Jet
variable {A : Type*} [Ring A] [StarRing A]

theorem reflected_mul (M N : PowerSeries A) :
    reflected (M*N) = reflected N * reflected M := by
  ext n
  simp only [reflected,coeff_mk,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    star_sum,star_mul]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub_one,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem reflected_one : reflected (1 : PowerSeries A) = 1 := by
  ext n
  simp [reflected,coeff_one,apply_ite star]

theorem reflected_pow (M : PowerSeries A) (k : ℕ) :
    reflected (M^k) = reflected M ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,reflected_one]
  | succ k ih => rw [pow_succ,reflected_mul,ih,← pow_succ']

theorem reflected_C (x : A) : reflected (C x) = C (star x) := by
  ext n
  simp [reflected,coeff_C,apply_ite star]

theorem reflected_X : reflected (X : PowerSeries A) = X := by
  ext n
  simp [reflected,coeff_X,apply_ite star]

theorem reflected_sub (M N : PowerSeries A) :
    reflected (M-N) = reflected M - reflected N := by
  ext n
  simp [reflected]

theorem reflected_argument {s : ℕ} (hs : 0 < s) (c : ℂ) :
    reflected (argument s c) = -argument s (-star c) := by
  have hh := congrArg reflected (Fundamental.argument_power hs c 0)
  rw [Fundamental.pole,pow_zero,pow_one,mul_one,smul_eq_C_mul,smul_eq_C_mul,mul_one,
    reflected_mul,reflected_sub,reflected_mul,reflected_C,reflected_C,reflected_X,
    star_mul,Complex.star_def,Complex.conj_I,map_natCast,neg_mul,map_neg,X_mul] at hh
  have h0 : constantCoeff (C ((s:ℂ)*Complex.I) - C (-star c) * X) ≠ 0 := by
    have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    simp [hn]
  rw [← neg_eq_iff_eq_neg]
  conv_rhs => unfold argument
  rw [eq_mul_inv_iff_mul_eq h0,
    map_neg,neg_mul,neg_mul,sub_neg_eq_add]
  rw [mul_comm (s:ℂ) Complex.I,Complex.star_def]
  linear_combination hh

end Jet

namespace Fundamental
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

theorem substitute_reflection {s : ℕ} (hs : 0 < s) (c : ℂ) (M : ℕ → A) :
    Jet.reflected (substitute s c M) =
      substitute s (-star c) (dilate (-1) (fun k => star (M k))) := by
  ext n
  rw [Jet.reflected,coeff_mk,substitute,coeff_mk,star_sum,substitute,coeff_mk]
  refine sum_congr rfl fun i _ => ?_
  have hh := congrArg (coeff n) (Jet.reflected_pow (Jet.argument s c) i)
  rw [Jet.reflected_argument hs,Jet.reflected,coeff_mk,← neg_one_smul ℂ,smul_pow,coeff_smul] at hh
  rw [star_smul,star_mul,hh,dilate,smul_smul]
  simp
  module

theorem Solution.shifted_unitary {q j : Triple A} {M : ℕ → Block A}
    (hm : Solution q j M) (hc : Compact q j) {s : ℕ} (hs : 0 < s) (c : ℂ) :
    Jet.reflected (substitute s c M) * substitute s (-star c) M = 1 := by
  rw [substitute_reflection hs,← substitute_product hs]
  change substitute s (-star c) (convolution (dilate (-1) (adjoint M)) M) = _
  rw [hm.unitary hc,substitute_const]

end Fundamental
end Kpz.Yangian.Corrected
