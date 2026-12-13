module

public import Quench.FK.Fourier

/-!
# Linear span of the positive character cone

Every even real function on a finite abelian group is a difference
of two observables with nonnegative character coefficients. The
symmetry under negation removes all sine coefficients.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {A : Type*} [Fintype A] [AddCommGroup A]

theorem quadrature_orthogonal (x y : A) :
    (∑ χ : AddChar A ℂ, quadrature χ x * quadrature χ y) =
      (1/2:ℝ) * ((if x = -y then Fintype.card A else 0 : ℝ) +
        (if x = y then Fintype.card A else 0 : ℝ)) := by
  have he (χ : AddChar A ℂ) : quadrature χ x * quadrature χ y =
      1/2*(quadrature χ (x+y) + quadrature χ (x-y)) := by
    simp only [quadrature,AddChar.map_add_eq_mul,sub_eq_add_neg,AddChar.map_neg_eq_inv,
      AddChar.inv_apply_eq_conj,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  simp only [he,← Finset.mul_sum,sum_add_distrib]
  simp only [quadrature,← Complex.re_sum,
    AddChar.sum_apply_eq_ite]
  simp [add_eq_zero_iff_eq_neg,sub_eq_zero,apply_ite Complex.re]

theorem quadrature_inverse (F : A → ℝ) (hF : ∀ x, F (-x) = F x) (y : A) :
    (∑ χ : AddChar A ℂ, ((∑ x, F x * quadrature χ x) / Fintype.card A) * quadrature χ y) =
      F y := by
  simp only [div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← Finset.mul_sum,quadrature_orthogonal]
  simp only [← mul_assoc,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
    Finset.sum_ite_eq',mem_univ,ite_true,hF]
  have h : (Fintype.card A : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem positive_span (F : A → ℝ) (hF : ∀ x, F (-x) = F x) :
    ∃ G H : A → ℝ, PositiveFourier G ∧ PositiveFourier H ∧ F = fun x => G x - H x := by
  let c (χ : AddChar A ℂ) := (∑ x, F x * quadrature χ x) / Fintype.card A
  let P (χ : AddChar A ℂ) (x : A) := max (c χ) 0 * quadrature χ x
  let N (χ : AddChar A ℂ) (x : A) := max (-c χ) 0 * quadrature χ x
  refine ⟨fun x => ∑ χ, P χ x,fun x => ∑ χ, N χ x,
    PositiveFourier.sum _ (fun χ _ => (PositiveFourier.basic χ).scale _ (le_max_right _ _)),
    PositiveFourier.sum _ (fun χ _ => (PositiveFourier.basic χ).scale _ (le_max_right _ _)),?_⟩
  funext y
  rw [← sum_sub_distrib]
  refine (quadrature_inverse F hF y).symm.trans (sum_congr rfl fun χ _ => ?_)
  have he : c χ = max (c χ) 0 - max (-c χ) 0 := by
    rcases le_total (c χ) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)];ring
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  exact congrArg (· * quadrature χ y) he |>.trans (sub_mul _ _ _)

end Quench.FK
