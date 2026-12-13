module

public import Squeezing.WeakAxisChain

@[expose] public section

/-!
# Splitting the polarized input at a chosen energy scale

A finite-dimensional self-adjoint generator has an invertible imaginary
shift. Its inverse gives two vectors with complementary squared norms.
No modification of the physical initial state is required.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {b : ℕ} {g a h : ℝ} {v w : Space N}


namespace Resolvent
variable {G : Op N}

omit [NeZero N] in
theorem real_diag (hs : star G = G) (v : Space N) :
    (⟪v,G v⟫_ℂ).im = 0 := by
  have hh := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs
  have he : conj ⟪v,G v⟫_ℂ = ⟪v,G v⟫_ℂ := by
    rw [inner_conj_symm,hh.apply_clm]
  have ht := congrArg Complex.im he
  rw [Complex.conj_im] at ht
  linarith

def shift (G : Op N) (h : ℝ) : Op N := (h:ℂ) • 1 + I • G

omit [NeZero N] in
theorem shift_norm (hs : star G = G) (h : ℝ) (v : Space N) :
    ‖shift G h v‖^2 = h^2*‖v‖^2 + ‖G v‖^2 := by
  rw [shift,add_apply,smul_apply,smul_apply,one_apply_eq_self,norm_add_sq (𝕜:=ℂ),
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,RCLike.re_to_complex,
    Complex.re_ofReal_mul,Complex.I_mul_re,real_diag hs,norm_smul,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_pow,sq_abs]
  ring

omit [NeZero N] in
theorem solve (hs : star G = G) (hp : 0 < h) (w : Space N) :
    ∃ φ : Space N, ‖φ‖ ≤ ‖w‖ ∧ -I • G φ = (h:ℂ) • (φ-w) := by
  have hi : Function.Injective (shift G h).toLinearMap := by
    intro x y he
    have h₀ : shift G h (x-y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr he
    have ht := shift_norm hs h (x-y)
    rw [h₀,norm_zero] at ht
    by_contra hn
    have hq := mul_pos (sq_pos_of_pos hp) (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)))
    linarith only [ht,hq,sq_nonneg ‖G (x-y)‖]
  obtain ⟨φ,hφ⟩ := LinearMap.injective_iff_surjective.mp hi ((h:ℂ) • w)
  change shift G h φ = _ at hφ
  refine ⟨φ,?_,?_⟩
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
    have ht := shift_norm hs h φ
    rw [hφ,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
    linarith only [ht,sq_nonneg ‖G φ‖]
  rw [shift,add_apply,smul_apply,smul_apply,one_apply_eq_self] at hφ
  rw [neg_smul,smul_sub,←hφ]
  abel

omit [NeZero N] in
theorem value {φ : Space N} (hφ : -I • G φ = (h:ℂ) • (φ-w)) :
    G φ = (-(h:ℂ)*I) • (w-φ) := by
  have ht := congrArg (fun x => I • x) hφ
  simp only [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] at ht
  rw [ht]
  module

omit [NeZero N] in
theorem norm_eq {φ : Space N} (hh : 0 < h) (hφ : -I • G φ = (h:ℂ) • (φ-w)) :
    ‖G φ‖ = h*‖w-φ‖ := by
  rw [value hφ,norm_smul,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hh]


omit [NeZero N] in
theorem overlap {φ : Space N} (hφ : -I • G φ = (h:ℂ) • (φ-w)) :
    ⟪w-φ,G w⟫_ℂ = ⟪w-φ,G (w-φ)⟫_ℂ + (-(h:ℂ)*I)*((‖w-φ‖^2:ℝ):ℂ) := by
  have he := congrArg (fun x => ⟪w-φ,x⟫_ℂ) (value hφ)
  change ⟪w-φ,G φ⟫_ℂ = _ at he
  simp only [inner_smul_right,inner_self_eq_norm_sq_to_K] at he
  change ⟪w-φ,G φ⟫_ℂ = (-(h:ℂ)*I)*((‖w-φ‖:ℂ)^2) at he
  rw [map_sub,inner_sub_right,he,Complex.ofReal_pow,sub_add_cancel]

omit [NeZero N] in
theorem parts {φ : Space N} (hs : star G = G) (hφ : -I • G φ = (h:ℂ) • (φ-w)) :
    h*‖w-φ‖^2 ≤ ‖⟪w-φ,G w⟫_ℂ‖ ∧
      |expval G (w-φ)| ≤ ‖⟪w-φ,G w⟫_ℂ‖ := by
  have hi := Complex.abs_im_le_norm ⟪w-φ,G w⟫_ℂ
  have hr := Complex.abs_re_le_norm ⟪w-φ,G w⟫_ℂ
  have he := overlap hφ
  have hu : (⟪w-φ,G w⟫_ℂ).im = -(h*‖w-φ‖^2) := by
    rw [he,Complex.add_im,real_diag hs]
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      Complex.neg_im,Complex.neg_re,Complex.I_re,Complex.I_im]
    ring
  have ht : (⟪w-φ,G w⟫_ℂ).re = expval G (w-φ) := by
    rw [he,Complex.add_re,expval]
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      Complex.neg_im,Complex.neg_re,Complex.I_re,Complex.I_im]
    ring
  rw [hu,abs_neg] at hi
  rw [ht] at hr
  exact ⟨(le_abs_self _).trans hi,hr⟩

end Resolvent

end Squeezing.WeakAxis
