module

public import Quench.Three.Contour.HarmonicBarrier

/-!
# An upper rectangle with controlled vertical sides

The right side contributes an exponentially decaying error in height,
with coefficient proportional to the system size. Crude growth bounds
on the horizontal segments suffice to retain exponential decay on a
slice between them.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Quench.Potts.HarmonicBox

open Real

def outerScale (A : ℝ) := (2*A+8) * exp (4/3)
def sliceScale (A : ℝ) := 2 * outerScale A / cos (4/3)

variable {N A Y y : ℝ}

theorem outerScale_lower (hA : 0 ≤ A) : 2*A+8 ≤ outerScale A :=
  le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by norm_num))

theorem outer_cos_pos : 0 < cos (4/3) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩

theorem sliceScale_nonneg (hA : 0 ≤ A) : 0 ≤ sliceScale A :=
  div_nonneg (mul_nonneg (by norm_num) (by linarith [outerScale_lower hA])) outer_cos_pos.le

theorem outer_profile (hA : 0 ≤ A) (hY : 1 ≤ Y) (hy : y = 1 ∨ y = 4*Y) :
    A * (1+y) ≤ outerScale A * profile (4/3) 0 (2*Y) y := by
  have h := outerScale_lower hA
  have ho : 0 ≤ outerScale A := by linarith
  rw [profile, mul_add (outerScale A)]
  rcases hy with rfl | rfl
  · have he : outerScale A * exp (4/3 * (0-1)) = 2*A+8 := by
      rw [outerScale, mul_assoc, ← exp_add]
      norm_num
    linarith [mul_nonneg ho (exp_pos (4/3 * (1-2*Y))).le]
  have he : (1+4*Y) ≤ 2 * exp (4/3 * (4*Y-2*Y)) := by
    linarith [add_one_le_exp (4/3 * (4*Y-2*Y))]
  refine le_trans (mul_le_mul_of_nonneg_left he hA) ?_
  rw [← mul_assoc]
  exact le_add_of_nonneg_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)

theorem outer_decay (hA : 0 ≤ A) (hy : 1 ≤ y) :
    8 * exp (-π*y) ≤ outerScale A * profile (4/3) 0 (2*Y) y := by
  refine mul_le_mul (by linarith [outerScale_lower hA]) ?_ (exp_pos _).le
    (by linarith [outerScale_lower hA])
  refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
  nlinarith [pi_gt_three]

theorem upper_slice {f : ℂ → ℂ} {t : ℂ} (hN : 0 ≤ N) (hA : 0 ≤ A) (hY : 1 ≤ Y)
    (hd : ∀ z ∈ box (1/2) (5/2) 1 (4*Y), DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ box (1/2) (5/2) 1 (4*Y), ‖f z‖ ≤ exp (N*(A*(1+z.im))))
    (hl : ∀ z ∈ box (1/2) (5/2) 1 (4*Y), z.re = 1/2 → ‖f z‖ ≤ 6)
    (hr : ∀ z ∈ box (1/2) (5/2) 1 (4*Y), z.re = 5/2 →
      ‖f z‖ ≤ exp (log 6 + N*(8*exp (-π*z.im))))
    (ht : 1/2 ≤ t.re) (ht' : t.re ≤ 5/2) (hy : t.im = Y) :
    ‖f t‖ ≤ exp (log 6 + N * (sliceScale A * exp (-(4/3)*Y))) := by
  have ho : 0 ≤ outerScale A := by linarith [outerScale_lower hA]
  have he : ∀ z ∈ box (1/2) (5/2) 1 (4*Y),
      z.re = 1/2 ∨ z.re = 5/2 ∨ z.im = 1 ∨ z.im = 4*Y →
      ‖f z‖ ≤ exp (log 6 + N * outerScale A * profile (4/3) 0 (2*Y) z.im) := by
    intro z hz he
    rw [mul_assoc]
    rcases he with he | he | he
    · refine (hl z hz he).trans ?_
      exact (exp_log (by norm_num : (0:ℝ) < 6)).symm.le.trans
        (exp_le_exp.mpr (le_add_of_nonneg_right
          (mul_nonneg hN (mul_nonneg ho (profile_pos _ _ _ _).le))))
    · exact (hr z hz he).trans (exp_le_exp.mpr (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (outer_decay hA hz.2.2.1) hN)))
    exact (hb z hz).trans (exp_le_exp.mpr (le_add_of_nonneg_of_le
      (log_nonneg (by norm_num)) (mul_le_mul_of_nonneg_left (outer_profile hA hY he) hN)))
  have h := profile_maximum (m := 3/2) (r := 1) (by positivity)
    (by norm_num : (0:ℝ) ≤ 4/3) (by norm_num) (by linarith [pi_gt_three])
    (by norm_num) (by norm_num) hd he (z := t) ⟨ht,ht',by linarith,by linarith⟩
  rw [hy, profile, mul_one, zero_sub, show Y-2*Y = -Y by ring, mul_neg] at h
  exact h.trans_eq (by unfold sliceScale; ring_nf)

end Quench.Potts.HarmonicBox
end
