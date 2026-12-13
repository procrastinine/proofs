module

public import Squeezing.PairFrequencyOne
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Nonlinear susceptibility of the one-sided pairs

The squared precession frequency changes by the square of the field
induced by the charge. We therefore differentiate the response as
a function of the squared frequency. Its slope is strictly negative
even at frequencies where the sine vanishes.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One
open Set Filter

def numerator (v : ℝ) := 2*v + v*Real.cos v - 3*Real.sin v

def numerator₁ (v : ℝ) := 2 - 2*Real.cos v - v*Real.sin v

def numerator₂ (v : ℝ) := Real.sin v - v*Real.cos v

def F (x : ℝ) := if x = 0 then 1/6 else (1-Real.sinc (Real.sqrt x))/x

def F₁ (x : ℝ) := if x = 0 then -1/120 else
  -numerator (Real.sqrt x)/(2*Real.sqrt x^5)

def F₂ (x : ℝ) := if x = 0 then 1/2520 else
  (5*numerator (Real.sqrt x)-Real.sqrt x*numerator₁ (Real.sqrt x))/(4*Real.sqrt x^7)

def field (f : ℝ → ℝ) (N : ℝ) (d : ℕ) (γ W g t y : ℝ) :=
  g^2*t/N * ∑ j : Fin d, (freq d γ W j*t)*f ((freq d γ W j*t)^2+y)

def U := field F
def U₁ := field F₁
def U₂ := field F₂

theorem numerator_deriv (v : ℝ) : HasDerivAt numerator (numerator₁ v) v := by
  have hv := hasDerivAt_id' v
  convert ((hv.const_mul 2).add (hv.mul (Real.hasDerivAt_cos v))).sub
    ((Real.hasDerivAt_sin v).const_mul 3) using 1
  · rfl
  unfold numerator₁
  ring

theorem numerator₁_deriv (v : ℝ) : HasDerivAt numerator₁ (numerator₂ v) v := by
  convert (((Real.hasDerivAt_cos v).const_mul 2).const_sub 2).sub
    ((hasDerivAt_id' v).mul (Real.hasDerivAt_sin v)) using 1
  · rfl
  unfold numerator₂
  ring

theorem numerator₂_deriv (v : ℝ) : HasDerivAt numerator₂ (v*Real.sin v) v := by
  convert (Real.hasDerivAt_sin v).sub ((hasDerivAt_id' v).mul (Real.hasDerivAt_cos v)) using 1
  · rfl
  ring

theorem from_zero (f g : ℝ → ℝ) (hf : f 0 = 0) (hd : ∀ v, HasDerivAt f (g v) v)
    {v : ℝ} (hv : 0 < v) : ∃ s ∈ Ioo 0 v, f v = v*g s := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g hv
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  rw [hf,sub_zero,sub_zero] at he
  exact ⟨s,hs,by rw [he,mul_div_cancel₀ _ hv.ne']⟩

theorem numerator₂_pos {v : ℝ} (hv : 0 < v) (hv' : v ≤ Real.pi) : 0 < numerator₂ v := by
  obtain ⟨s,hs,he⟩ := from_zero numerator₂ (fun x => x*Real.sin x)
    (by simp [numerator₂]) numerator₂_deriv hv
  rw [he]
  exact mul_pos hv (mul_pos hs.1 (Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans_le hv')))

theorem numerator₁_pos {v : ℝ} (hv : 0 < v) (hv' : v ≤ Real.pi) : 0 < numerator₁ v := by
  obtain ⟨s,hs,he⟩ := from_zero numerator₁ numerator₂ (by simp [numerator₁]) numerator₁_deriv hv
  rw [he]
  exact mul_pos hv (numerator₂_pos hs.1 (hs.2.le.trans hv'))

theorem numerator_pos {v : ℝ} (hv : 0 < v) : 0 < numerator v := by
  rcases le_total v Real.pi with h|h
  · obtain ⟨s,hs,he⟩ := from_zero numerator numerator₁ (by simp [numerator]) numerator_deriv hv
    rw [he]
    exact mul_pos hv (numerator₁_pos hs.1 (hs.2.le.trans h))
  unfold numerator
  nlinarith [Real.pi_gt_three,Real.neg_one_le_cos v,Real.sin_le_one v]

theorem F₁_neg {x : ℝ} (hx : 0 < x) : F₁ x < 0 := by
  rw [F₁,ite_eq_right hx.ne']
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (numerator_pos (Real.sqrt_pos.mpr hx))) (by positivity)

theorem F_sq {v : ℝ} (hv : 0 < v) : F (v^2) = (v-Real.sin v)/v^3 := by
  rw [F,ite_eq_right (sq_pos_of_pos hv).ne',Real.sqrt_sq hv.le,Real.sinc_of_ne_zero hv.ne']
  field_simp

theorem F_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt F (F₁ x) x := by
  have hs := (hasDerivAt_id' x).sqrt hx.ne'
  have hp := Real.sqrt_pos.mpr hx
  have hd := (hs.sub hs.sin).div (hs.pow 3) (pow_ne_zero _ hp.ne')
  have he : F =ᶠ[nhds x] ((fun y => Real.sqrt y) - fun y => Real.sin (Real.sqrt y)) /
      (fun y => Real.sqrt y)^3 := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    simpa only [Real.sq_sqrt hy.le] using! F_sq (Real.sqrt_pos.mpr hy)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  norm_num [F₁,hx.ne',numerator]
  field_simp
  ring

theorem F₁_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt F₁ (F₂ x) x := by
  have hs := (hasDerivAt_id' x).sqrt hx.ne'
  have hp := Real.sqrt_pos.mpr hx
  have hd := ((numerator_deriv (Real.sqrt x)).comp x hs).neg.div
    ((hs.pow 5).const_mul 2) (show 2*Real.sqrt x^5 ≠ 0 by positivity)
  have he : F₁ =ᶠ[nhds x] (fun y => -numerator (Real.sqrt y)/(2*Real.sqrt y^5)) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [F₁,ite_eq_right hy.ne']
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  · rfl
  norm_num [F₂,hx.ne',Function.comp_def]
  field_simp
  ring

end Squeezing.PairNoise.Frequency.One
