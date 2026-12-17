import Kpz.YangianEnergy.TiltRemainder
import Kpz.ThermalState.MidpointDecay

/-!
# Differentiating a boost identity with a small remainder

Centre the inserted charge W once at zero field. The error from
keeping this centring fixed is a product of two changes of means,
hence quadratic in the spin field. A single finite difference now
controls the derivative of the boost identity, without differentiating
a bound on an imaginary-time integral.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Kpz.ThermalHierarchy

variable {d n : ℕ} [NeZero d] {H W Y A P : Obs d n} {δ t : ℝ}

private def insertion (H W A P : Obs d n) := ThermalState.centered H 1 W * A - P

private lemma insertion_norm (hh : Hᴴ = H) (W A P : Obs d n) :
    ‖insertion H W A P‖ ≤ 2*‖W‖*‖A‖ + ‖P‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_centered_le H 1 hh W) (norm_nonneg _))

omit [NeZero d] in
private lemma insertion_mean (H G W A P : Obs d n) :
    gibbs G 1 (insertion H W A P) =
      (connected G 1 W A - gibbs G 1 P) +
      (gibbs G 1 W - gibbs H 1 W) * gibbs G 1 A := by
  rw [insertion, ThermalState.centered, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    gibbs_sub, gibbs_sub, gibbs_smul, connected]
  ring

omit [NeZero d] in
private lemma insertion_cov (hy : gibbs H 1 Y = 0) (hw : Commute W Y) (A P : Obs d n) :
    connected H 1 Y (insertion H W A P) =
      connected H 1 W (Y*A) - gibbs H 1 (Y*P) := by
  rw [connected, hy, zero_mul, sub_zero, insertion, ThermalState.centered, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← hw.eq, Matrix.mul_assoc, gibbs_sub, gibbs_sub, gibbs_smul, connected]

private lemma insertion_bound (hh : Hᴴ = H) (hy : Yᴴ = Y) (hc : Commute H Y)
    (ha : gibbs H 1 A = 0)
    (he : ‖connected (tilt H 1 Y t) 1 W A - gibbs (tilt H 1 Y t) 1 P‖ ≤ δ) :
    |(gibbs (tilt H 1 Y t) 1 (insertion H W A P)).re| ≤
      δ + 4 * ‖Y‖^2 * ‖W‖ * ‖A‖ * t^2 := by
  have h₁ := tilt_mean_difference 1 hh hy hc W 0 t
  have h₂ := tilt_mean_difference 1 hh hy hc A 0 t
  rw [tilt_gibbs, sub_zero, Real.norm_eq_abs] at h₁
  rw [tilt_gibbs, ha, sub_zero, sub_zero, Real.norm_eq_abs] at h₂
  apply (Complex.abs_re_le_norm _).trans
  rw [insertion_mean]
  refine (norm_add_le _ _).trans (add_le_add he ?_)
  rw [norm_mul]
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show 2 * ‖Y‖ * ‖W‖ * |t| * (2 * ‖Y‖ * ‖A‖ * |t|) =
       4 * ‖Y‖^2 * ‖W‖ * ‖A‖ * |t|^2 by ring, sq_abs]

private lemma remainder_abs {a b x D : ℝ} (ht : 0 < t)
    (he : |a - b - t*x| ≤ D) :
    t * |x| ≤ |a| + |b| + D := by
  rw [← abs_of_pos ht, ← abs_mul]
  have h := abs_sub_le (t*x) (a-b) 0
  rw [sub_zero, sub_zero, abs_sub_comm (t*x)] at h
  rw [add_comm] at h
  exact h.trans (add_le_add (abs_sub _ _) he)

theorem derivative_error (hh : Hᴴ = H) (hy : Yᴴ = Y) (hc : Commute H Y)
    (ha : gibbs H 1 A = 0) (hz : gibbs H 1 Y = 0) (hw : Commute W Y)
    (he : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      ‖connected (tilt H 1 Y b) 1 W A - gibbs (tilt H 1 Y b) 1 P‖ ≤ δ)
    (ht : 0 < t) (ht' : t ≤ 1) :
    t * |-(connected H 1 W (Y*A)).re + (gibbs H 1 (Y*P)).re| ≤
      2*δ + ‖Y‖^2 * (16 * ‖W‖ * ‖A‖ + 6 * ‖P‖) * t^2 := by
  have h := tilt_remainder 1 hh hy hc (insertion H W A P) (L := 1) (by norm_num) 0 ht
  rw [zero_add, div_one, div_one, div_one] at h
  have h₁ := insertion_bound hh hy hc ha (he t ht.le ht')
  have h₂ := insertion_bound hh hy hc ha (he 0 le_rfl zero_le_one)
  rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h₂
  have he₀ : tilt H 1 Y 0 = H := by simp [tilt]
  have h₃ := remainder_abs ht h
  rw [he₀, insertion_cov hz hw, Complex.sub_re, neg_sub, sub_eq_neg_add] at h₃
  rw [he₀] at h₂
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (insertion_norm hh W A P) (show 0 ≤ 6 * ‖Y‖^2 by positivity)) (sq_nonneg t)
  exact (h₃.trans (add_le_add (add_le_add h₁ h₂) h₄)).trans_eq (by ring)

end Kpz.Yangian.Periodic
