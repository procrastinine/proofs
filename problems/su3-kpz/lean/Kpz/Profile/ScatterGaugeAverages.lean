import Kpz.Profile.ScatterGaugeInnovation

/-!
# Averaging nearly orthogonal vectors

The tests may vary within each scale and can have either sign. Only
the total variation, diagonal norm and cross-scale bounds enter the
estimate. A single colour can be selected after bounding the full
sum over all colours.
-/

noncomputable section
open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.LaxFamily
open Kpz.Fibre Kpz.Setting
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Profile.Cut.Contact

variable {α β E : Type} [Fintype α] [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def covariance (X Y : β → E) := ∑ j, (⟪X j,Y j⟫_ℂ).re

lemma covariance_self (X : β → E) : covariance X X = ∑ j, ‖X j‖^2 := by
  exact Finset.sum_congr rfl (fun j _ => by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),RCLike.re_to_complex])

lemma covariance_symm (X Y : β → E) : covariance X Y = covariance Y X := by
  unfold covariance
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←inner_conj_symm,Complex.conj_re]

lemma covariance_sum (X Y : α → β → E) :
    covariance (fun j => ∑ i, X i j) (fun j => ∑ i, Y i j) =
      ∑ i, ∑ k, covariance (X i) (Y k) := by
  simp only [covariance,sum_inner]
  simp only [inner_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

lemma covariance_bound (X Y : β → E) :
    |covariance X Y| ≤ (covariance X X + covariance Y Y)/2 := by
  rw [covariance_self,covariance_self,←Finset.sum_add_distrib,Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  nlinarith [sq_nonneg (‖X i‖-‖Y i‖)]

lemma sum_variance (X : α → β → E) {D B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ i, covariance (X i) (X i) ≤ D)
    (ho : ∀ i j, i ≠ j → |covariance (X i) (X j)| ≤ B) :
    ∑ j, ‖∑ i, X i j‖^2 ≤ Fintype.card α * (D + Fintype.card α*B) := by
  classical
  rw [← covariance_self (fun j => ∑ i, X i j),covariance_sum]
  apply (Finset.sum_le_card_nsmul Finset.univ _ (D+Fintype.card α*B) ?_).trans_eq
  · rw [nsmul_eq_mul,Finset.card_univ]
  intro i _
  let f := fun j => (if i=j then D else 0) + B
  have h (j : α) : covariance (X i) (X j) ≤ f j := by
    by_cases e : i=j
    · subst j
      exact (hd i).trans (by simp [f,hb])
    simp only [f,ite_eq_right e,zero_add]
    exact (le_abs_self _).trans (ho i j e)
  exact (Finset.sum_le_sum (fun j _ => h j)).trans_eq (by
    simp [f,Finset.sum_add_distrib])

lemma sum_variance_at (X : α → β → E) {D B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ i, covariance (X i) (X i) ≤ D)
    (ho : ∀ i j, i ≠ j → |covariance (X i) (X j)| ≤ B) (j : β) :
    ‖∑ i, X i j‖^2 ≤ Fintype.card α * (D + Fintype.card α*B) :=
  (Finset.single_le_sum (f := fun j => ‖∑ i, X i j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (sum_variance X hb hd ho)

end Kpz.Profile.Cut.Contact
