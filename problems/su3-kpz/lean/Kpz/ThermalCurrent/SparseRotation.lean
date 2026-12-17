import Kpz.ThermalCurrent.SparseAdjoint

/-!
# Commutator error for transporting an adjoint multiplet

For a gate linear in the spin generators the physical part of the
commutator cancels exactly. Only the commutator with a register
coefficient remains. In particular, its cost grows linearly in the
number of selected sites, irrespective of their separation.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalTransport Kpz.Rows.Finite
namespace Sparse

open Turn
open scoped MatrixOrder ComplexOrder

variable {X : Fin N → Obs d n} {E : Finset (Fin n)} {M ε : ℝ}
  {H : Fin N → Matrix α α ℂ} {c : ℂ} {R : Local α d}


/-- The same linear expression as in Turn.LinearGate before embedding
the physical site in an interval. -/
def LocalForm (V : Rep G (Fin d)) (H : Fin N → Matrix α α ℂ) (c : ℂ)
    (R : Local α d) :=
  R = (∑ a, auxHom α _ (H a) * siteHom α _ (V.T a)) + c • 1

theorem LocalForm.linear (h : LocalForm V H c R) (n : ℕ) :
    LinearGate V H c (fun i : Fin n => thA i R) := by
  unfold LocalForm at h
  intro i
  simp only [h, map_add,map_sum,map_mul,map_smul,map_one,thA_aux,thA_site]

theorem LocalForm.commute (h : LocalForm V H c R) (Y : Local α d) :
    adM Y R = ∑ a, adM Y (auxHom α _ (H a) * siteHom α _ (V.T a)) := by
  rw [h,map_add,map_smul,map_sum,ad_eq_zero (show Y * 1 = 1 * Y by simp),smul_zero,add_zero]

theorem LinearGate.selected_commute {Z : Fin n → Joint α d n} (h : LinearGate V H c Z)
    (E : Finset (Fin n)) (Y : Joint α d n) :
    adM Y (∑ i ∈ E, Z i) =
      ∑ a, adM Y (auxHom α _ (H a) * siteHom α _ (selected V E a)) := by
  unfold Turn.LinearGate at h
  simp only [selected,map_sum,Finset.mul_sum,h,map_add,map_smul,
    ad_eq_zero (show Y * 1 = 1 * Y by simp),smul_zero,add_zero]
  rw [Finset.sum_comm]

theorem amplify_error (ha : Adjoint V X) (he : ∀ a, OnSites E (X a))
    (Y : Local α d) (B : Matrix α α ℂ) (a : Fin N) :
    amplify V X (adM Y (auxHom α _ B * siteHom α _ (V.T a))) -
      adM (amplify V X Y) (auxHom α _ B * siteHom α _ (selected V E a)) =
    amplify V X (adM Y (auxHom α _ B) * siteHom α _ (V.T a)) -
      amplify V X (adM Y (auxHom α _ B)) * siteHom α _ (selected V E a) := by
  have h₁ : amplify V X (adM Y (auxHom α _ B)) =
      adM (amplify V X Y) (auxHom α _ B) := by
    rw [ad_apply,map_sub,amplify_left,amplify_right]; rfl
  have h₂ : amplify V X (adM Y (siteHom α _ (V.T a))) =
      adM (amplify V X Y) (siteHom α _ (selected V E a)) := by
    rw [ad_skew,map_neg,amplify_ad ha he,ad_skew (amplify V X Y)]
  rw [ad_mul,ad_mul (amplify V X Y),map_add,amplify_left,h₁,h₂,add_sub_add_right_eq_sub]

theorem LocalForm.register_comm (h : LocalForm V H c R)
    (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) (a : Fin N) :
    ‖adM (auxHom α _ (H a)) R‖ ≤ ε * Turn.cost V := by
  rw [h.commute,Turn.cost,Finset.mul_sum]
  refine norm_sum_le_of_le _ fun b _ => ?_
  have h₁ : adM (auxHom α (Fin d) (H a)) (auxHom α _ (H b)) =
      auxHom α _ (adM (H a) (H b)) := by simp only [ad_apply,map_mul,map_sub]
  rw [ad_mul,ad_eq_zero (aux_site_comm _ _),Matrix.mul_zero,add_zero,h₁]
  exact (norm_mul_le ..).trans (mul_le_mul ((norm_register _).trans (hc a b))
    (norm_siteHom _ _) (norm_nonneg _) ((norm_nonneg _).trans (hc a b)))

variable [NeZero d]

theorem LocalForm.error_bound (h : LocalForm V H c R)
    (ha : Adjoint V X) (he : ∀ a, OnSites E (X a))
    (hm : 0 ≤ M) (hx : ∀ a, ‖X a‖ ≤ M) {Y : Local α d}
    {K : ℝ} (hk : 0 ≤ K) (hd : ∀ a, ‖adM Y (auxHom α _ (H a))‖ ≤ K) :
    ‖amplify V X (adM Y R) - adM (amplify V X Y) (∑ i ∈ E, thA i R)‖ ≤
      (liftCost V * M * K * (1 + (E.card:ℝ))) * Turn.cost V := by
  rw [h.commute,LinearGate.selected_commute (h.linear n),map_sum,← sum_sub_distrib,
    Turn.cost,Finset.mul_sum]
  have hp := liftCost_nonneg V
  refine norm_sum_le_of_le _ fun a _ => ?_
  rw [amplify_error ha he]
  refine (norm_sub_le ..).trans ((add_le_add
    ((amplify_bound hx V _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le ..).trans (mul_le_mul (hd a) (norm_siteHom _ _) (norm_nonneg _) hk))
      (by positivity)))
    ((norm_mul_le ..).trans (mul_le_mul
      ((amplify_bound hx V _).trans (mul_le_mul_of_nonneg_left (hd a) (by positivity)))
      ((norm_siteHom _ _).trans (norm_selected V E a)) (norm_nonneg _) (by positivity)))).trans_eq ?_)
  ring

end Sparse
end Kpz.ThermalCurrent
