module

public import Quench.Three.Contour.HarmonicOuter

/-!
# Propagation from horizontal slices to the central angles

A second cosine has width 3/2. Together the two exponents are
10/3, strictly larger than π. This leaves decay when the truncation
height grows like the logarithm of the system size divided by π.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Quench.Potts.HarmonicBox

open Real

def coreScale (A : ℝ) := 2 * sliceScale A / cos (3/2)

variable {N A Y y : ℝ}

theorem core_cos_pos : 0 < cos (3/2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩

theorem coreScale_nonneg (hA : 0 ≤ A) : 0 ≤ coreScale A :=
  div_nonneg (mul_nonneg (by norm_num) (sliceScale_nonneg hA)) core_cos_pos.le

theorem core_profile (hy : y = -Y ∨ y = Y) : 1 ≤ profile 2 (-Y) Y y := by
  rcases hy with rfl | rfl
  · rw [profile, sub_self, mul_zero, exp_zero]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [profile, sub_self, mul_zero, exp_zero]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem core_profile_bound (Y y : ℝ) :
    profile 2 (-Y) Y y ≤ 2 * (exp (-2*Y) * exp (2*|y|)) := by
  rw [profile, ← exp_add, two_mul (exp _)]
  exact add_le_add (exp_le_exp.mpr (by linarith [neg_le_abs y]))
    (exp_le_exp.mpr (by linarith [le_abs_self y]))

theorem central_rectangle {f : ℂ → ℂ} {t : ℂ} (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hd : ∀ z ∈ box (1/2) 2 (-Y) Y, DifferentiableAt ℂ f z)
    (hl : ∀ z ∈ box (1/2) 2 (-Y) Y, z.re = 1/2 ∨ z.re = 2 → ‖f z‖ ≤ 6)
    (hh : ∀ z ∈ box (1/2) 2 (-Y) Y, |z.im| = Y →
      ‖f z‖ ≤ exp (log 6 + N * (sliceScale A * exp (-(4/3)*Y))))
    (ht : 1/2 ≤ t.re) (ht' : t.re ≤ 2) (hy : |t.im| ≤ Y) :
    ‖f t‖ ≤ exp (log 6 + N * exp (-(10/3)*Y) * (coreScale A * exp (2*|t.im|))) := by
  let q := N * (sliceScale A * exp (-(4/3)*Y))
  have hs := sliceScale_nonneg hA
  have hq : 0 ≤ q := by unfold q; positivity
  have he : ∀ z ∈ box (1/2) 2 (-Y) Y,
      z.re = 1/2 ∨ z.re = 2 ∨ z.im = -Y ∨ z.im = Y →
      ‖f z‖ ≤ exp (log 6 + q * profile 2 (-Y) Y z.im) := by
    intro z hz h
    have hs : z.re = 1/2 ∨ z.re = 2 ∨ z.im = -Y ∨ z.im = Y := h
    rw [← or_assoc] at hs
    rcases hs with hg | hg
    · exact (hl z hz hg).trans ((exp_log (by norm_num : (0:ℝ)<6)).symm.le.trans
        (exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg hq (profile_pos _ _ _ _).le))))
    have hz' : |z.im| = Y := by
      have hY := (abs_nonneg _).trans hy
      rcases hg with h | h <;> simp [h, abs_of_nonneg hY]
    exact (hh z hz hz').trans (exp_le_exp.mpr (add_le_add le_rfl
      (le_mul_of_one_le_right hq (core_profile hg))))
  have h := profile_maximum (m := 5/4) (r := 3/4) hq (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num) (by linarith [pi_gt_three]) (by norm_num) (by norm_num) hd he
    (z := t) ⟨ht,ht',abs_le.mp hy⟩
  rw [show (2:ℝ) * (3/4) = 3/2 by ring] at h
  refine h.trans (exp_le_exp.mpr (add_le_add le_rfl ?_))
  refine (mul_le_mul_of_nonneg_left (core_profile_bound _ _) (div_nonneg hq core_cos_pos.le)).trans_eq ?_
  rw [show -(10/3)*Y = -(4/3)*Y + -2*Y by ring, exp_add]
  unfold q coreScale
  ring

end Quench.Potts.HarmonicBox
end
