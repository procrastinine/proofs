import Kpz.YangianEnergy.TiltRemainder

/-!
# An insertion of a conserved charge

A total charge has extensive norm and may overlap both observables.
A difference quotient in its conjugate field bounds the covariance
with this extra factor using only covariances of the original pair.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.Yangian.Periodic

open Kpz.ThermalHierarchy

variable {d n : ℕ} [NeZero d] {H Q X A : Obs d n} {b : ℝ}

theorem field_remainder (hh : Hᴴ = H) (hq : Qᴴ = Q) (hc : Commute H Q)
    (X : Obs d n) (hb : 0 ≤ b) :
    ‖gibbs (tilt H 1 Q b) 1 X + b • connected H 1 Q X - gibbs H 1 X‖ ≤
      6 * ‖Q‖^2 * ‖X‖ * b^2 := by
  let f := fun t : ℝ => gibbs (tilt H 1 Q t) 1 X + t • connected H 1 Q X
  let g := fun t : ℝ => -connected (tilt H 1 Q t) 1 Q X + connected H 1 Q X
  have hd (t : ℝ) : HasDerivAt f (g t) t :=
    (tilt_mean_deriv 1 hh hq hc X t).add (hasDerivAt_id' t |>.smul_const _ |>.congr_deriv
      (by rw [one_smul]))
  have he := (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (C := 6 * ‖Q‖^2 * ‖X‖ * b)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => by
      unfold g
      rw [neg_add_eq_sub, norm_sub_rev]
      have h := tilt_connected_difference 1 hh hq hc X 0 t
      rw [show tilt H 1 Q 0 = H by simp [tilt],sub_zero,Real.norm_eq_abs,
        abs_of_nonneg ht.1] at h
      exact h.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
    (Set.left_mem_Icc.mpr hb) (Set.right_mem_Icc.mpr hb)
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hb,mul_assoc _ b b,← pow_two] at he
  simpa only [f,show tilt H 1 Q 0 = H by simp [tilt],zero_smul,add_zero] using he

theorem field_insertion (hh : Hᴴ = H) (hq : Qᴴ = Q) (hc : Commute H Q)
    (hz : gibbs H 1 Q = 0) (hx : gibbs H 1 X = 0) (A : Obs d n) (hb : 0 < b) :
    b * ‖connected H 1 (Q * X) A‖ ≤
      ‖connected (tilt H 1 Q b) 1 X A‖ + ‖connected H 1 X A‖ +
        16 * ‖Q‖^2 * ‖X‖ * ‖A‖ * b^2 := by
  let J := tilt H 1 Q b
  let Z := X * ThermalState.centered H 1 A
  have he : connected H 1 Q Z = connected H 1 (Q * X) A := by
    rw [connected,hz,zero_mul,sub_zero,connected]
    unfold Z ThermalState.centered
    rw [← mul_assoc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, gibbs_sub,
      gibbs_smul, mul_comm (gibbs H 1 A)]
  have ha : gibbs H 1 Z = connected H 1 X A := by
    unfold Z ThermalState.centered
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, gibbs_sub,gibbs_smul,
      mul_comm (gibbs H 1 A)]
    rfl
  have hj : gibbs J 1 Z = connected J 1 X A + gibbs J 1 X * (gibbs J 1 A - gibbs H 1 A) := by
    unfold Z ThermalState.centered
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, gibbs_sub, gibbs_smul,
      connected]
    ring
  have hs := field_remainder hh hq hc Z hb.le
  rw [he,ha,hj] at hs
  have hi (Y : Obs d n) : ‖gibbs J 1 Y - gibbs H 1 Y‖ ≤ 2 * ‖Q‖ * ‖Y‖ * b := by
    have h := tilt_mean_difference 1 hh hq hc Y 0 b
    rwa [show tilt H 1 Q 0 = H by simp [tilt],sub_zero,Real.norm_eq_abs,abs_of_pos hb] at h
  have hy := hi X
  rw [hx,sub_zero] at hy
  have ht := mul_le_mul hy (hi A) (norm_nonneg _) (by positivity)
  rw [← norm_mul] at ht
  have hn := (norm_mul_le X _).trans
    (mul_le_mul_of_nonneg_left (norm_centered_le H 1 hh A) (norm_nonneg X))
  have hu := hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (by positivity)) (sq_nonneg _))
  conv_lhs => rw [← Real.norm_of_nonneg hb.le, ← norm_smul]
  exact (show ∀ a c d e : ℂ, ‖d‖ ≤ ‖a+c+d-e‖ + ‖e‖ + (‖a‖ + ‖c‖) from fun a c d e => by
    simpa only [sub_add_cancel,add_sub_cancel_left] using
      ((norm_sub_le (a+c+d-e+e) (a+c)).trans
        (add_le_add (norm_add_le _ _) (norm_add_le _ _)))) _ _ _ _
    |>.trans ((add_le_add (add_le_add_left hu _) (add_le_add_right ht _)).trans_eq (by unfold J; ring))

end Kpz.Yangian.Periodic
