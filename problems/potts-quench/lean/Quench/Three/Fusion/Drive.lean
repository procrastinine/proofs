module

public import Quench.Three.Fusion.Radial
public import Quench.Three.Contour.Lifts

/-!
# An exact logarithm of the first field

The two scalar logarithms are taken in the right half-plane. Their
order is interchanged by translation through one, so the balance of
the two translated logarithms holds as an equality before reduction
modulo any period.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Contour

def driveLog (n : ℕ) (z : ℂ) :=
  ((2*n : ℕ) : ℂ) * (log (1-mode z) - log (1+mode z))

variable {z : ℂ} {n : ℕ}

theorem mode_minus (h : 0 < z.im) : 1-mode z ∈ slitPlane := by
  have ht := (re_le_norm (mode z)).trans_lt (mode_lt h)
  exact Or.inl (by simpa using sub_pos.mpr ht)

theorem mode_plus (h : 0 < z.im) : 1+mode z ∈ slitPlane := by
  have hm := (abs_re_le_norm (mode z)).trans_lt (mode_lt h)
  exact Or.inl (by simp; linarith [(abs_lt.mp hm).1])

theorem mode_sq_ne (h : 0 < z.im) : 1-mode z^2 ≠ 0 := by
  rw [show 1-mode z^2 = (1-mode z)*(1+mode z) by ring]
  exact mul_ne_zero (slitPlane_ne_zero (mode_minus h)) (slitPlane_ne_zero (mode_plus h))

theorem driveLog_exp (h : 0 < z.im) :
    exp (driveLog n z) = drive n z := by
  rw [driveLog,exp_nat_mul,exp_sub,exp_log (slitPlane_ne_zero (mode_minus h)),
    exp_log (slitPlane_ne_zero (mode_plus h)),drive,scale_mode,mul_pow,pow_mul I,I_sq,
    ← parityFactor, ← mul_assoc, parityFactor_sq, one_mul]

theorem driveLog_balance (n : ℕ) (z : ℂ) :
    driveLog n (z-1/2) + driveLog n (z+1/2) = 0 := by
  rw [driveLog,driveLog,mode_left,mode_shift,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem driveLog_analytic (n : ℕ) (h : 0 < z.im) : AnalyticAt ℂ (driveLog n) z := by
  have hm : AnalyticAt ℂ mode z :=
    (show Differentiable ℂ mode from fun w => (mode_diff w).differentiableAt).analyticAt _
  exact analyticAt_const.mul (((analyticAt_const.sub hm).clog (mode_minus h)).sub
    ((analyticAt_const.add hm).clog (mode_plus h)))

theorem driveLog_lifts (h : 0 < z.im) : LogAt (drive n) (driveLog n) z := by
  refine ⟨driveLog_analytic _ h,?_⟩
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds h)] with w hw
  exact driveLog_exp hw

theorem driveLog_deriv (n : ℕ) (h : 0 < z.im) :
    deriv (driveLog n) z = (n:ℂ) * (-4 * frequency * mode z / (1-mode z^2)) := by
  have h₁ := ((mode_diff z).const_sub 1).clog (mode_minus h)
  have h₂ := ((mode_diff z).const_add 1).clog (mode_plus h)
  have hd := (h₁.sub h₂).const_mul (((2*n : ℕ) : ℂ))
  refine hd.deriv.trans ?_
  push_cast
  rw [show 1-mode z^2 = (1-mode z)*(1+mode z) by ring]
  field_simp [slitPlane_ne_zero (mode_minus h),slitPlane_ne_zero (mode_plus h)]
  ring

end Quench.Potts.Three.Spectral
end
