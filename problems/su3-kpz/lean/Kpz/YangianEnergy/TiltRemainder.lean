import Kpz.YangianEnergy.Geometric
import Kpz.ThermalState.Decay

/-!
# Quadratic remainder for a Gibbs mean in a conserved field

A crude operator-norm bound suffices. The cost is quadratic in the
norm of the conserved observable producing the field and linear in
the norm of the measured observable.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Kpz.ThermalHierarchy Set

variable {d n : ℕ} [NeZero d] {H X : Obs d n} (β : ℝ)
    (hh : Hᴴ = H) (hx : Xᴴ = X) (hc : Commute H X) (Y : Obs d n)

include hh hx hc

lemma tilt_mean_difference (s t : ℝ) :
    ‖gibbs (tilt H β X t) 1 Y - gibbs (tilt H β X s) 1 Y‖ ≤
      2 * ‖X‖ * ‖Y‖ * ‖t-s‖ := by
  refine (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => gibbs (tilt H β X u) 1 Y)
    (f' := fun u => -connected (tilt H β X u) 1 X Y)
    (fun u _ => (tilt_mean_deriv β hh hx hc Y u).hasDerivWithinAt)
    (fun u _ => ?_) (Set.mem_univ s) (Set.mem_univ t)
  rw [norm_neg]
  exact norm_connected _ _ (tilt_herm hh hx β u) X Y

lemma tilt_connected_difference (s t : ℝ) :
    ‖connected (tilt H β X t) 1 X Y - connected (tilt H β X s) 1 X Y‖ ≤
      6 * ‖X‖^2 * ‖Y‖ * ‖t-s‖ := by
  let g := fun u => gibbs (tilt H β X u) 1
  have hg (u : ℝ) (Z : Obs d n) : ‖g u Z‖ ≤ ‖Z‖ := norm_gibbs_le _ _ _ (tilt_herm hh hx β u)
  have hd (Z : Obs d n) : ‖g t Z - g s Z‖ ≤ 2 * ‖X‖ * ‖Z‖ * ‖t-s‖ :=
    tilt_mean_difference β hh hx hc Z s t
  have he : connected (tilt H β X t) 1 X Y - connected (tilt H β X s) 1 X Y =
      (g t (X*Y) - g s (X*Y)) - ((g t X - g s X) * g t Y + g s X * (g t Y - g s Y)) := by
    unfold connected g
    ring
  rw [he]
  have h₁ := (hd (X*Y)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_mul_le X Y) (by positivity)) (norm_nonneg _))
  have h₂ := mul_le_mul (hd X) (hg t Y) (norm_nonneg _) (by positivity)
  have h₃ := mul_le_mul (hg s X) (hd Y) (norm_nonneg _) (norm_nonneg _)
  rw [← norm_mul] at h₂ h₃
  refine (norm_sub_le _ _).trans ((add_le_add h₁
    ((norm_add_le _ _).trans (add_le_add h₂ h₃))).trans_eq ?_)
  ring

theorem tilt_remainder {L : ℝ} (hL : 1 ≤ |L|) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    |(gibbs (tilt H β X (s+t)) 1 Y).re / L - (gibbs (tilt H β X s) 1 Y).re / L -
      t * (-(connected (tilt H β X s) 1 X Y).re / L)| ≤ 6 * ‖X‖^2 * ‖Y‖ * t^2 := by
  let f := fun x => (gibbs (tilt H β X x) 1 Y).re / L
  let g := fun x => -(connected (tilt H β X x) 1 X Y).re / L
  have hd (x : ℝ) : HasDerivAt f (g x) x := (tilt_real_deriv β hh hx hc Y x).div_const L
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g (lt_add_of_pos_right s ht)
    hf.continuousOn (fun x _ => hd x)
  rw [add_sub_cancel_left, eq_div_iff ht.ne', mul_comm] at he
  change |f (s+t) - f s - t * g s| ≤ _
  rw [← he, ← mul_sub, abs_mul, abs_of_pos ht]
  have h₁ : |g u - g s| ≤ 6 * ‖X‖^2 * ‖Y‖ * t := by
    unfold g
    rw [← sub_div, neg_sub_neg, abs_div, abs_sub_comm, ← Complex.sub_re]
    have h₂ := tilt_connected_difference β hh hx hc Y s u
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hu.1)] at h₂
    refine (div_le_self (abs_nonneg _) hL).trans ((Complex.abs_re_le_norm _).trans
      (h₂.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))))
    linarith [hu.2]
  exact (mul_le_mul_of_nonneg_left h₁ ht.le).trans_eq (by ring)

end Kpz.Yangian.Periodic
