import Kpz.YangianCorrected.SubstitutionProduct
import Kpz.YangianCorrected.ConjugationJet

/-!
# The first two logarithmic coefficients after a rapidity shift
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Fundamental

open PowerSeries Finset Conjugation
variable {A : Type*} [Ring A] [Algebra ℂ A] {s : ℕ}

def lead (s : ℕ) : ℂ := ((s:ℂ)*Complex.I)⁻¹ * (2:ℂ)⁻¹

lemma argument_one (hs : 0 < s) (c : ℂ) :
    coeff 1 (Jet.argument s c) = ((s:ℂ)*Complex.I)⁻¹ := by
  have he := argument_coefficient hs c 0 0
  rw [Jet.argument_zero s c (by decide : 0 < 0+1)] at he
  simp only [zero_add,pow_one,mul_zero,sub_zero,pow_zero,coeff_one,ite_true] at he
  exact eq_inv_of_mul_eq_one_right he

lemma substitute_one (hs : 0 < s) (c : ℂ) (M : ℕ → A) :
    coeff 1 (substitute s c M) = lead s • M 1 := by
  simp [substitute,sum_range_succ,lead,argument_one hs]

lemma argument_two (hs : 0 < s) (c : ℂ) :
    coeff 2 (Jet.argument s c) = c * ((s:ℂ)*Complex.I)⁻¹ ^ 2 := by
  have h : (s:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hs.ne') Complex.I_ne_zero
  have he := argument_coefficient hs c 1 0
  simp only [zero_add,Nat.reduceAdd,pow_one,pow_zero,coeff_one,ite_false,one_ne_zero,argument_one hs] at he
  apply mul_left_cancel₀ h
  rw [sub_eq_zero.mp he]
  field_simp

lemma substitute_two (hs : 0 < s) (c : ℂ) (M : ℕ → A) :
    coeff 2 (substitute s c M) =
      (lead s)^2 • M 2 + ((lead s)^2 * (2*c)) • M 1 := by
  have he : coeff 0 (Jet.argument s c) = 0 := by
    simpa only [pow_one] using Jet.argument_zero s c (by decide : 0 < 1)
  have h₂ : coeff 2 (Jet.argument s c ^ 2) = ((s:ℂ)*Complex.I)⁻¹ ^ 2 := by
    rw [pow_two,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [sum_range_succ,he,argument_one hs,pow_two]
  simp only [substitute,coeff_mk,sum_range_succ,range_zero,Finset.sum_empty,
    zero_add,pow_zero,coeff_one,ite_false,OfNat.ofNat_ne_zero,zero_mul,
    zero_smul,pow_one,h₂,argument_two hs,lead]
  module

lemma substitute_log (hs : 0 < s) (c : ℂ) (M : ℕ → A) :
    secondLog (substitute s c M) =
      (lead s)^2 • (2*M 2 - M 1 * M 1) + ((lead s)^2 * (4*c)) • M 1 := by
  rw [secondLog,substitute_one hs,substitute_two hs,smul_mul_assoc,mul_smul_comm,smul_smul]
  simp only [two_mul]
  module

end Kpz.Yangian.Corrected.Fundamental
