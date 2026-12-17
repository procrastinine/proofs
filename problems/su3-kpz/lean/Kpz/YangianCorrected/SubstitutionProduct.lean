import Kpz.YangianCorrected.SpectralRecurrence

/-!
# Substitution preserves formal products

The coefficient of a product is a noncommutative convolution. Peeling
off the constant term of one series reduces the identity to the previous
coefficient, with the same physical parameter in both factors.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Fundamental
open Finset PowerSeries
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem substitute_zero (s : ℕ) (c : ℂ) (M : ℕ → A) : coeff 0 (substitute s c M) = M 0 := by
  simp [substitute]

theorem substitute_add (s : ℕ) (c : ℂ) (M N : ℕ → A) :
    substitute s c (fun k => M k + N k) = substitute s c M + substitute s c N := by
  ext n
  simp [substitute,smul_add,sum_add_distrib]

theorem substitute_left (s : ℕ) (c : ℂ) (a : A) (M : ℕ → A) :
    substitute s c (fun k => a * M k) = C a * substitute s c M := by
  ext n
  rw [coeff_C_mul]
  simp only [substitute,coeff_mk,mul_sum,mul_smul_comm]

theorem substitute_right (s : ℕ) (c : ℂ) (a : A) (M : ℕ → A) :
    substitute s c (fun k => M k * a) = substitute s c M * C a := by
  ext n
  rw [coeff_mul_C]
  simp only [substitute,coeff_mk,sum_mul,smul_mul_assoc]

theorem substitute_const (s : ℕ) (c : ℂ) : substitute s c (delta A) = 1 := by
  ext n
  rw [substitute,coeff_mk,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ n))]
  · rw [delta,pow_zero,pow_zero,mul_one,coeff_one,coeff_one]
    split <;> simp
  · intro k _ hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [delta,smul_zero]

omit [Algebra ℂ A] in
theorem tail_product (M N : ℕ → A) :
    tail (convolution M N) = fun k => M 0 * tail N k + convolution (tail M) N k := by
  funext k
  rw [tail,convolution_tail M N]
  rfl

theorem product_residual {s : ℕ} (hs : 0 < s) (c : ℂ) (M N : ℕ → A) :
    X * (substitute s c (convolution (tail M) N) -
      substitute s c (tail M) * substitute s c N) =
    2 * pole s c * (substitute s c (convolution M N) - substitute s c M * substitute s c N) := by
  have hh := substitute_tail hs c (convolution M N)
  rw [tail_product,substitute_add,substitute_left,
    show convolution M N 0 = M 0 * N 0 by simp [convolution],map_mul] at hh
  have ha := substitute_tail hs c M
  have hb := substitute_tail hs c N
  have hc : C (M 0) * (X * substitute s c (tail N)) =
      2 * pole s c * (C (M 0) * (substitute s c N - C (N 0))) := by
    rw [hb,mul_assoc,mul_assoc]
    linear_combination (norm := noncomm_ring)
      -2 * pole_central s c (C (M 0)) * (substitute s c N - C (N 0))
  rw [mul_add,← mul_assoc X, X_mul,mul_assoc (C (M 0)),hc] at hh
  linear_combination (norm := noncomm_ring) hh - ha * substitute s c N

theorem residual_ext {s : ℕ} (hs : 0 < s) (c : ℂ) (U V : PowerSeries A)
    (he : X*V = 2*pole s c * U) (n : ℕ) (hu : coeff n U = 0) (hv : coeff n V = 0) :
    coeff (n+1) U = 0 := by
  have ht := congrArg (coeff (n+1)) he
  rw [coeff_succ_X_mul,hv,mul_assoc,two_mul,map_add,pole,sub_mul,
    smul_mul_assoc,one_mul,smul_mul_assoc,map_sub,coeff_smul,coeff_smul,
    coeff_succ_X_mul,hu,smul_zero,sub_zero] at ht
  have hz : (s:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hs.ne') Complex.I_ne_zero
  have h0 : ((s:ℂ) * Complex.I) • coeff (n+1) U = 0 := by
    apply twice_cancel
    rw [two_mul,← ht,mul_zero]
  exact (smul_eq_zero.mp h0).resolve_left hz

theorem substitute_product {s : ℕ} (hs : 0 < s) (c : ℂ) (M N : ℕ → A) :
    substitute s c (convolution M N) = substitute s c M * substitute s c N := by
  apply sub_eq_zero.mp
  ext n
  rw [map_zero]
  induction n generalizing M with
  | zero =>
    rw [map_sub,substitute_zero,coeff_zero_eq_constantCoeff_apply (substitute s c M * _),
      map_mul,← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,
      substitute_zero,substitute_zero]
    simp [convolution]
  | succ n ih => exact residual_ext hs c _ _ (product_residual hs c M N) n (ih _) (ih _)

end Kpz.Yangian.Corrected.Fundamental
