import Kpz.Profile.ScatterGaugeCauchy

/-!
# The drift of the temporal Green density

A change of spectral origin changes the square of the width by a
factor whose first derivative is minus four times the rapidity.
The first rapidity moment below determines the resulting translation.
-/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace Kpz.Profile.Gauge
open Scatter Scatter.Cell

variable {d : ℕ} [NeZero d] {C : Cutoff} {ε r s v : ℝ}

lemma temporal_green (d : ℕ) (hr : 0 < r) (v : ℝ) :
    continuumGreen d 1 r v = 2*v*r^2/(π*d*denominator r v^3) := by
  rw [continuumGreen,rational,ite_eq_right (by decide : (1:Fin 2) ≠ 0)]
  by_cases hd : d = 0
  · simp [hd]
  have hh := denominator_pos hr v
  field_simp
  ring

lemma temporal_deriv (d : ℕ) [NeZero d] (hr : 0 < r) (v : ℝ) :
    deriv (fun y => continuumGreen d 1 y v) r =
      4*v*r/(π*d*denominator r v^3) - 3*v*r^3/(π*d*denominator r v^4) := by
  have he : (fun y => continuumGreen d 1 y v) =ᶠ[𝓝 r]
      fun y => 2*v*y^2/(π*d*denominator y v^3) :=
    (lt_mem_nhds hr).mono fun y hy => temporal_green _ hy _
  have hh := denominator_pos hr v
  have hpos : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hd : HasDerivAt (fun y => denominator y v) (r/2) r :=
    ((((hasDerivAt_id' r).pow 2).div_const 4).const_add (v^2)).congr_deriv (by ring)
  have h := (((hasDerivAt_id' r).pow 2).const_mul (2*v)).div
    ((hd.pow 3).const_mul (π*d)) (by simp only [Pi.pow_apply]; positivity)
  rw [he.deriv_eq]
  refine h.deriv.trans ?_
  norm_num only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

lemma temporal_density (C : Cutoff) (hr : 0 < r) (ε v : ℝ) :
    continuumWeight C d 1 ε r v =
      2*v*r^2/(π*d*denominator r v^3) *
      ((4/r - 3*r/denominator r v)*deriv (C.atScale ε) r +
        deriv (deriv (C.atScale ε)) r) := by
  have hh := denominator_pos hr v
  rw [continuumWeight,temporal_deriv _ hr,temporal_green _ hr]
  field_simp

def shape (C : Cutoff) (d : ℕ) (r v : ℝ) := continuumWeight C d 1 1 r v

lemma unit_shape (C : Cutoff) (hr : 0 < r) (v : ℝ) :
    shape C d r v =
      2*v*r^2/(π*d*denominator r v^3) *
      ((4/r - 3*r/denominator r v)*deriv C.c r + deriv (deriv C.c) r) := by
  rw [shape,temporal_density C hr,show C.atScale 1 = C.c by ext;simp [Cutoff.atScale]]

lemma tilt_shape (C : Cutoff) (hr : 0 < r) (v : ℝ) :
    r * (r^2*(r*v)*shape C d r (r*v)) =
      2/(π*d) * ((4*deriv C.c r + r*deriv (deriv C.c) r)*greenMoment 3 v -
        3*deriv C.c r*greenMoment 4 v) := by
  have hh := denominator_pos hr (r*v)
  rw [unit_shape _ hr,show denominator r (r*v) = r^2*(v^2+1/4) by unfold Cell.denominator;ring]
  unfold greenMoment
  field_simp
  ring

lemma tilt_integral (C : Cutoff) (hr : 0 < r) :
    Integrable (fun v => r^2*v*shape C d r v) ∧
    (∫ v, r^2*v*shape C d r v) = 2/d * (r*deriv (deriv C.c) r - 2*deriv C.c r) := by
  let f := fun v => r^2*v*shape C d r v
  obtain ⟨hi,hj,hi',hj'⟩ := greenMoment_integrals
  have h₁ := hi.const_mul (4*deriv C.c r + r*deriv (deriv C.c) r)
  have h₂ := hj.const_mul (3*deriv C.c r)
  have he : (fun v => r*f (r*v)) = (fun v => 2/(π*d) *
      ((4*deriv C.c r + r*deriv (deriv C.c) r)*greenMoment 3 v -
        3*deriv C.c r*greenMoment 4 v)) := funext (tilt_shape C hr)
  have hf : Integrable (fun v => r*f (r*v)) := he.symm ▸ (h₁.sub h₂).const_mul _
  have hj₁ : Integrable (fun v => f (r*v)) := by
    simpa only [inv_mul_cancel_left₀ hr.ne'] using hf.const_mul r⁻¹
  refine ⟨(integrable_comp_mul_left_iff f hr.ne').mp hj₁,?_⟩
  have h := congrArg (fun g : ℝ → ℝ => ∫ v, g v) he
  rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr hr),
    mul_inv_cancel_left₀ hr.ne',integral_const_mul,integral_sub h₁ h₂,integral_const_mul,
    integral_const_mul,hi',hj'] at h
  refine h.trans ?_
  field_simp
  ring

end Kpz.Profile.Gauge
