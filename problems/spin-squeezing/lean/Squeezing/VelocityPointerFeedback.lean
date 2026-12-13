module

public import Squeezing.VelocityPointerPlanar
public import Squeezing.WardCharged

@[expose] public section

/-!
# Feedback by the measured angle

A charge-one observable is rotated toward the positive real axis.
Every invariant expectation is unchanged by this last step, even
when the angle is chosen separately for each measurement outcome.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {N w : ℕ} {Q A X Y : Op N} {r : ℝ}

def gain (r : ℝ) (z : ℂ) := Complex.exp (↑(-z.arg * r) * Complex.I)

def feedback (Q : Op N) (z : ℂ) := propagator Q (-z.arg)

theorem gain_unit (r : ℝ) (z : ℂ) : ‖gain r z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem gain_pos (z : ℂ) : gain 1 z * z = (‖z‖:ℂ) := by
  have he : gain 1 z * Complex.exp (z.arg*Complex.I) = 1 := by
    rw [gain,mul_one,Complex.ofReal_neg,neg_mul,Complex.exp_neg,
      inv_mul_cancel₀ (Complex.exp_ne_zero _)]
  calc
    _ = gain 1 z * ((‖z‖:ℂ) * Complex.exp (z.arg*Complex.I)) := by
      rw [Complex.norm_mul_exp_arg_mul_I]
    _ = (gain 1 z * Complex.exp (z.arg*Complex.I)) * (‖z‖:ℂ) := by ring
    _ = _ := by rw [he,one_mul]

theorem gain_neg (z : ℂ) : gain (-1) z * star z = (‖z‖:ℂ) := by
  have he : star (gain 1 z) = gain (-1) z := by
    have h : (star (gain 1 z)) * gain 1 z = 1 := by
      rw [Complex.star_def,RCLike.conj_mul,gain_unit]
      simp
    have hi : gain (-1) z * gain 1 z = 1 := by
      rw [gain,gain,←Complex.exp_add,←add_mul,←Complex.ofReal_add]
      ring_nf
      rw [Complex.ofReal_zero,zero_mul,Complex.exp_zero]
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h.trans hi.symm)
  have h := congrArg star (gain_pos z)
  rw [star_mul,he,mul_comm,Complex.star_def,Complex.conj_ofReal] at h
  exact h

theorem feedback_unit (hq : Q.toLinearMap.IsSymmetric) (z : ℂ) :
    feedback Q z ∈ unitary (Op N) := propagator_unitary hq _

theorem feedback_fixed (hq : Q.toLinearMap.IsSymmetric) (ha : Commute Q A) (z : ℂ) :
    star (feedback Q z)*A*feedback Q z = A := by
  have hc : Commute (feedback Q z) A := propagator_commutes ha _
  rw [mul_assoc,←hc.eq,←mul_assoc,(feedback_unit hq z).1,one_mul]

theorem feedback_level (z : ℂ) {d : ℂ} {v : Space N} (h : Q v = d • v) :
    feedback Q z v = Complex.exp ((-Complex.I*↑(-z.arg))*d) • v := by
  apply exp_eigen
  rw [smul_apply,h,smul_smul]

theorem charge_step (ha : Charged Q A r) {d : ℂ} {v : Space N} (h : Q v = d • v) :
    Q (A v) = (d+r:ℂ) • A v := by
  have he := congrArg (fun X : Op N => X v) ha.eq
  simp only [sub_apply,mul_apply_eq_comp,h,map_smul,smul_apply] at he
  rw [add_smul,add_comm]
  exact sub_eq_iff_eq_add.mp he

theorem rotate (hq : Q.toLinearMap.IsSymmetric) (ha : Charged Q A r) (z : ℂ) :
    A * feedback Q z = gain r z • (feedback Q z * A) := by
  obtain ⟨b,d,hb⟩ := eigenbasis _ hq
  apply on_basis b
  intro i
  rw [mul_apply_eq_comp,feedback_level z (hb i),map_smul,smul_apply,mul_apply_eq_comp,
    feedback_level z (charge_step ha (hb i)),smul_smul,gain,←Complex.exp_add]
  push_cast
  congr 2
  ring

theorem rotate_error (hq : Q.toLinearMap.IsSymmetric) (ha : Charged Q A r)
    {z y : ℂ} (he : gain r z * y = (‖z‖:ℂ)) (v : Space N) :
    ‖A (feedback Q z v) - (‖z‖:ℂ) • feedback Q z v‖ = ‖A v - y • v‖ := by
  have h : A (feedback Q z v) - (‖z‖:ℂ) • feedback Q z v =
      gain r z • feedback Q z (A v - y • v) := by
    rw [←mul_apply_eq_comp,rotate hq ha,smul_apply,mul_apply_eq_comp,map_sub,map_smul,
      smul_sub,smul_smul,he]
  rw [h,norm_smul,gain_unit,one_mul,unit_norm (feedback_unit hq _)]

def aligned (Q : Op N) (p : Meter X) (s : Meter Y) (j : Outcome w) :=
  feedback Q (mark p s j) * joint p s j

theorem aligned_channel (p : Meter X) (s : Meter Y) (hq : Q.toLinearMap.IsSymmetric)
    (ha : Commute Q A) (w : ℕ) [NeZero w] :
    ∑ j : Outcome w, star (aligned Q p s j)*A*aligned Q p s j =
      ∑ j : Outcome w, star (discard p s j)*A*discard p s j := by
  rw [←double_channel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aligned,star_mul,mul_assoc,←mul_assoc,←mul_assoc,mul_assoc (star (joint p s j)),
    mul_assoc (star (joint p s j)),feedback_fixed hq ha]

theorem aligned_errors (p : Meter X) (s : Meter Y) (hq : Q.toLinearMap.IsSymmetric)
    (ha : Charged Q (X+Complex.I • Y) 1) (hx : star X = X) (hy : star Y = Y)
    (w : ℕ) [NeZero w] (v : Space N) :
    (∑ j : Outcome w, ‖(X+Complex.I • Y) (aligned Q p s j v) -
      (‖mark p s j‖:ℂ) • aligned Q p s j v‖^2) ≤ loss X Y w * ‖v‖^2 ∧
    (∑ j : Outcome w, ‖star (X+Complex.I • Y) (aligned Q p s j v) -
      (‖mark p s j‖:ℂ) • aligned Q p s j v‖^2) ≤ loss X Y w * ‖v‖^2 := by
  constructor
  · simp only [aligned,mul_apply_eq_comp,rotate_error hq ha (gain_pos _)]
    exact raising_error p s w v
  · simp only [aligned,mul_apply_eq_comp,rotate_error hq (ha.adjoint hq) (gain_neg _)]
    exact lowering_error p s hx hy w v

theorem aligned_skew (p : Meter X) (s : Meter Y) (hq : Q.toLinearMap.IsSymmetric)
    (ha : Charged Q (X+Complex.I • Y) 1) (hx : star X = X) (hy : star Y = Y)
    (w : ℕ) [NeZero w] (v : Space N) :
    ∑ j : Outcome w, ‖((X+Complex.I • Y)-star (X+Complex.I • Y)) (aligned Q p s j v)‖^2 ≤
      4 * loss X Y w * ‖v‖^2 := by
  obtain ⟨h₁,h₂⟩ := aligned_errors p s hq ha hx hy w v
  have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2)
  rw [←Finset.sum_add_distrib,Finset.mul_sum] at h
  refine le_trans ?_ (h.trans_eq (by ring))
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sub_apply,←sub_sub_sub_cancel_right _ _ ((‖mark p s j‖:ℂ) • aligned Q p s j v)]
  exact norm_diff _ _

end Squeezing.Velocity.Pointer
