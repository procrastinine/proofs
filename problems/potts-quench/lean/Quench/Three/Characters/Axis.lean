module

public import Quench.Three.Characters.Series
public import Quench.Three.Characters.ThetaRoot

/-!
# A real interval of independent inverse temperatures

For every fixed positive right inverse temperature the tilt inversion
identity gives simultaneous inversion on a neighbourhood of that
point in the left variable.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex
open scoped Real

variable {z t : ℂ} {x y A w d : ℝ}

def axis (x : ℝ) := (x:ℂ)*I

@[simp] theorem axis_im (x : ℝ) : (axis x).im = x := by simp [axis]

theorem inverse_axis (x : ℝ) : -(1/axis x) = axis (1/x) := by
  simp [axis,mul_comm]

theorem turn_axis (x y : ℝ) :
    turn x (axis y) = ↑(Real.exp (-(2*π)*x*y)) := by
  rw [axis,turn,ofReal_exp]
  push_cast
  congr 1
  calc
    _ = 2*(π:ℂ)*x*y*(I*I) := by ring
    _ = _ := by rw [I_mul_I];ring

theorem series_axis (A w : ℝ) :
    series (axis (A*Real.exp (π*w))) (axis (A*Real.exp (-(π*w)))) =
      ↑(transform count A w) := by
  rw [series,transform,ofReal_tsum]
  refine tsum_congr fun a => ?_
  rw [mode,turn_axis,turn_axis,← ofReal_natCast,← ofReal_mul,← ofReal_mul,
    mul_assoc,← Real.exp_add,Label.weight,a.tilt_eq]
  congr 3
  ring

theorem axis_inversion (hy : 0 < y) :
    ∀ᶠ x : ℝ in 𝓝 y,
      series (axis x) (axis y) = series (-(1/axis x)) (-(1/axis y)) := by
  obtain ⟨d,hd,h⟩ := thermal_inversion
  let w (x : ℝ) := (Real.log x - Real.log y)/(2*π)
  have hc : ContinuousAt (fun x => |w x|) y := by
    unfold w
    have : y ≠ 0 := hy.ne'
    fun_prop
  have hw : |w y| < d := by simpa [w] using hd
  filter_upwards [lt_mem_nhds hy,hc.eventually (gt_mem_nhds hw)] with x hx hw'
  let A := y*Real.exp (π*w x)
  have ha : 0 < A := mul_pos hy (Real.exp_pos _)
  have h₁ : A*Real.exp (π*w x) = x := by
    unfold A
    rw [mul_assoc,← Real.exp_add,show π*w x + π*w x = Real.log x-Real.log y by
      unfold w;field_simp;ring,Real.exp_sub,Real.exp_log hx,Real.exp_log hy,mul_div_cancel₀ _ hy.ne']
  have h₂ : A*Real.exp (-(π*w x)) = y := by
    unfold A
    rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have hu := series_axis A (w x)
  have hv := series_axis (1/A) (-w x)
  rw [h₁,h₂,h A (w x) ha hw'] at hu
  rw [mul_neg,neg_neg,Real.exp_neg,one_div,← mul_inv, h₁,
    show Real.exp (π*w x) = (Real.exp (-(π*w x)))⁻¹ by rw [Real.exp_neg,inv_inv],
    ← mul_inv,h₂] at hv
  rw [inverse_axis,inverse_axis,one_div,one_div,hu,hv,one_div]

end Quench.Potts.Three.Modular
end
