module

public import Kpz.Profile.WaveSchurDivision

/-!
# From the complex Hessian to the variance of the integer law
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Kpz.Profile.Schur.ComplexKernel

open Axis

variable {b : ℝ → ℕ → ℝ} {L : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L)


/-- Derivative in the second coordinate. -/
def slope (b : ℝ → ℕ → ℝ) (L : ℝ) (p : ℂ × ℂ) :=
  fderiv ℂ (M b L) p (0,1)

include h hL

lemma differentiate {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    HasDerivAt (fun v => M b L (z,v)) (slope b L (z,w)) w :=
  (smooth_at h hL ⟨hz,hw⟩).hasFDerivAt.comp_hasDerivAt (f:=fun v => (z,v)) w
    (HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id' w))

lemma mixed_slope {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w => slope b L (w,z))
      (-(iteratedDeriv 2 (fun v => M b L (z,v)) z)) z := by
  let D := fderiv ℂ (slope b L) (z,z)
  have hd : HasFDerivAt (slope b L) D (z,z) :=
    ((two_derivatives h hL ⟨hz,hz⟩).2.clm_apply
      (differentiableAt_const (0,1))).hasFDerivAt
  have hi := hasDerivAt_id' z
  have hc := hasDerivAt_const z z
  have h₁ : HasDerivAt (fun w => slope b L (w,z)) (D (1,0)) z :=
    hd.comp_hasDerivAt (f:=fun w => (w,z)) z (HasDerivAt.prodMk hi hc)
  have h₂ : HasDerivAt (fun w => slope b L (z,w)) (D (0,1)) z :=
    hd.comp_hasDerivAt (f:=fun w => (z,w)) z (HasDerivAt.prodMk hc hi)
  have h₃ : HasDerivAt (fun w => slope b L (w,w)) (D (1,1)) z :=
    hd.comp_hasDerivAt (f:=fun w => (w,w)) z (HasDerivAt.prodMk hi hi)
  have h₀ : D (1,1) = 0 := by
    refine h₃.unique ((hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact (differentiate h hL hw hw).unique (zero_slope h hL hw)
  have hd₂ : iteratedDeriv 2 (fun v => M b L (z,v)) z = D (0,1) := by
    rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    refine (h₂.congr_of_eventuallyEq ?_).deriv
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact (differentiate h hL hz hw).deriv
  rw [show ((1:ℂ),(1:ℂ)) = (1,0)+(0,1) by simp, map_add] at h₀
  rw [hd₂,← eq_neg_of_add_eq_zero_left h₀]
  exact h₁

omit h hL in
def E (t : ℝ) := -(Real.exp t:ℂ)

omit h hL in
lemma E_ne (t : ℝ) : E t ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne')

omit h hL in
lemma E_deriv (t : ℝ) : HasDerivAt E (E t) t :=
  (Real.hasDerivAt_exp t).ofReal_comp.neg

lemma cast_derivative (t u : ℝ) :
    Complex.ofReal (deriv (fun l => K (b L) L (scale b L) l u) t) = slope b L (E u,E t) * E t := by
  have hd := (derivative_left h hL (scale b L) t u).differentiableAt.hasDerivAt.ofReal_comp
  refine hd.unique (((differentiate h hL (E_ne u) (E_ne t)).comp t
    (E_deriv t)).congr_of_eventuallyEq ?_)
  refine .of_forall fun v => ?_
  change _ = M b L (E u,E v)
  rw [symmetric, M, E,E,kernel_real]

theorem curvature (t : ℝ) :
    Complex.ofReal (Axis.mixed (b L) L (scale b L) t) =
      -(iteratedDeriv 2 (fun v => M b L (E t,v)) (E t)) * E t ^ 2 := by
  have hd := (mixed_series h hL (scale b L) t).differentiableAt.hasDerivAt.ofReal_comp
  rw [sq,← mul_assoc]
  refine hd.unique ((((mixed_slope h hL (E_ne t)).comp t
    (E_deriv t)).mul_const (E t)).congr_of_eventuallyEq ?_)
  exact .of_forall (cast_derivative h hL t)

end Kpz.Profile.Schur.ComplexKernel

