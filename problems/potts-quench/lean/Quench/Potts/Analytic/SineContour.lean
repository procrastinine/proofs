module

public import Quench.Potts.Analytic.SineKernel

/-!
# A rectangle estimate with cancellation along the two vertical edges
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Interpolation

open Real Set
open scoped ComplexConjugate

variable {a B T : ℝ} {z s : ℂ}
open HarmonicBox MeasureTheory

def slab (a T : ℝ) := box a (a+1) (-T) T

theorem exp_integral {V : ℝ} (hV : 0 ≤ V) (T : ℝ) :
    (∫ y in -T..T, V * (exp (π*y) + exp (-(π*y)))) ≤ 2 * V * exp (π*T) := by
  let g (x : ℝ) := exp (π*x) + exp (-(π*x))
  let f (x : ℝ) := (exp (π*x) - exp (-(π*x)))/π
  have hd (y : ℝ) : HasDerivAt f (g y) y := by
    have hh := (hasDerivAt_id' y).const_mul π
    have hh' := (hh.exp.sub hh.neg.exp).div_const π
    convert hh' using 1
    simp only [g,Pi.neg_apply]
    field_simp
    ring
  have hi : (∫ y in -T..T, g y) = f T - f (-T) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)
  change (∫ y in -T..T, V * g y) ≤ _
  rw [intervalIntegral.integral_const_mul,hi,show 2 * V * exp (π*T) = V * (2*exp (π*T)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hV
  unfold f
  rw [mul_neg,neg_neg,← sub_div,div_le_iff₀ pi_pos]
  nlinarith [two_le_pi,exp_pos (π*T),exp_pos (-(π*T))]

theorem vertical_integral {f : ℝ → ℂ} {V : ℝ} (ht : 0 ≤ T) (hv : 0 ≤ V)
    (hf : ∀ y ∈ Icc (-T) T, ‖f y‖ ≤ V * exp (π*|y|)) :
    ‖∫ y in -T..T, f y‖ ≤ 2 * V * exp (π*T) := by
  refine le_trans ?_ (exp_integral hv T)
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (Eventually.of_forall fun y hy => (hf y (Ioc_subset_Icc_self hy)).trans ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [show π*|y| = |π*y| by rw [abs_mul,abs_of_pos pi_pos]]
  exact mul_le_mul_of_nonneg_left (exp_abs_le _) hv

theorem horizontal_integral {f : ℝ → ℂ} {H : ℝ} (w : ℂ)
    (hi : IntervalIntegrable f volume a (a+1))
    (hf : ∀ x ∈ Icc a (a+1), ‖f x - w‖ ≤ H) :
    ‖(∫ x in a..a+1, f x) - w‖ ≤ H := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f x - w) (a := a) (b := a+1) (C := H)
    (by rw [uIoc_of_le (by linarith)];exact fun x hx => hf x (Ioc_subset_Icc_self hx))
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const,
    add_sub_cancel_left,one_smul,abs_one,mul_one] at he
  exact he

variable {f : ℂ → ℂ}

theorem lines (hf : ContinuousOn f (slab a T)) {y : ℝ} (hy : |y| ≤ T) :
    IntervalIntegrable (fun x : ℝ => f (x + y * Complex.I)) volume a (a+1) := by
  refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) (hf.comp (by fun_prop) ?_)
  intro x hx
  simp [slab,box]
  exact ⟨hx.1,hx.2,abs_le.mp hy⟩

theorem columns (ht : 0 ≤ T) (hf : ContinuousOn f (slab a T)) {x : ℝ}
    (hx : x ∈ Icc a (a+1)) :
    IntervalIntegrable (fun y : ℝ => f (x + y * Complex.I)) volume (-T) T := by
  refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) (hf.comp (by fun_prop) ?_)
  intro y hy
  simp [slab,box]
  exact ⟨hx.1,hx.2,hy⟩

theorem contour (ht : 0 ≤ T) (hf : AnalyticOnNhd ℂ f (slab a T)) :
    (∫ x : ℝ in a..a+1, f (x + ↑(-T)*Complex.I)) -
    (∫ x : ℝ in a..a+1, f (x + T*Complex.I)) =
    Complex.I * (∫ y : ℝ in -T..T, f (a + y*Complex.I) - f (↑(a+1:ℝ) + y*Complex.I)) := by
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ⟨a,-T⟩ ⟨a+1,T⟩ (hf.differentiableOn.mono (by
      intro s hs
      rw [Complex.mem_reProdIm,Set.uIcc_of_le (by dsimp;linarith),Set.uIcc_of_le (by dsimp;linarith)] at hs
      exact ⟨hs.1.1,hs.1.2,hs.2⟩))
  rw [intervalIntegral.integral_sub (columns ht hf.continuousOn (left_mem_Icc.mpr (by linarith)))
    (columns ht hf.continuousOn (right_mem_Icc.mpr (by linarith)))]
  simp only [smul_eq_mul] at he
  linear_combination he


theorem contour_norm {H V : ℝ} {w : ℂ} (ht : 0 ≤ T) (hv : 0 ≤ V)
    (hf : AnalyticOnNhd ℂ f (slab a T))
    (h₁ : ∀ s ∈ slab a T, s.im = -T → ‖f s - (-w)‖ ≤ H)
    (h₂ : ∀ s ∈ slab a T, s.im = T → ‖f s - w‖ ≤ H)
    (h₃ : ∀ s ∈ slab a T, s.re = a → ‖f s - f (s+1)‖ ≤ V * exp (π*|s.im|)) :
    ‖w‖ ≤ H + V * exp (π*T) := by
  let b := ∫ x : ℝ in a..a+1, f (x + ↑(-T)*Complex.I)
  let t := ∫ x : ℝ in a..a+1, f (x + T*Complex.I)
  have hb : ‖b-(-w)‖ ≤ H := horizontal_integral (-w)
    (lines hf.continuousOn (y := -T) (by simp [abs_of_nonneg ht])) (by
      intro x hx
      apply h₁
      · simp [slab,box,hx.1,hx.2];linarith
      · simp)
  have hu : ‖t-w‖ ≤ H := horizontal_integral w
    (lines hf.continuousOn (y := T) (by simp [abs_of_nonneg ht])) (by
      intro x hx
      apply h₂
      · simp [slab,box,hx.1,hx.2];linarith
      · simp)
  have hv' : ‖b-t‖ ≤ 2*V*exp (π*T) := by
    unfold b t
    rw [contour ht hf,norm_mul,Complex.norm_I,one_mul]
    apply vertical_integral ht hv
    intro y hy
    have hs : (a:ℂ) + y*Complex.I ∈ slab a T := by simp [slab,box,hy.1,hy.2]
    have he := h₃ _ hs (by simp)
    rw [show (a:ℂ) + y*Complex.I + 1 = ↑(a+1:ℝ)+y*Complex.I by push_cast; ring] at he
    simpa using he
  have hm := norm_sub_le (b-(-w)-(t-w)) (b-t)
  rw [show b-(-w)-(t-w)-(b-t) = 2*w by ring,norm_mul,Complex.norm_ofNat] at hm
  linarith [norm_sub_le (b-(-w)) (t-w)]
end Quench.Potts.Interpolation
end
