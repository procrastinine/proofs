module

public import Squeezing.WeakAxisMinimumBias

@[expose] public section

/-!
# Readout axes that require no fit to the graph

An error of order one in the slope of the readout axis changes
the leading cost at cube root shear. Using the exact ideal slope
or its cubic correction gives the optimal coefficient.
-/

noncomputable section
namespace Squeezing.WeakAxis
namespace Minimum
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
  GraphCost Parity GraphSpin.Angle
open Velocity (translate translate_sub translate_smul)
open Filter
open scoped Topology InnerProductSpace

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {a δ t z : ℕ → ℝ}
  {κ c b : ℝ}


open CollectiveTraces (unitScale)
variable {N : ℕ} {ρ : Op N} {ℓ : ℕ → ℝ}

def tiltCost (ρ : Op N) (l : ℝ) := axisCost ρ (unitScale l) (-l*unitScale l)

theorem tilt_witness (h : Centered ρ) (hp : magnetization ρ ≠ 0) (l : ℝ) :
    Witness ρ (tiltCost ρ l) := axis_witness h hp (scale_unit l)

theorem tilt_eq (h : Centered ρ) (l : ℝ) :
    tiltCost ρ l = (spinDet ρ+(cross ρ-l)^2)/(magnetization ρ^2*(1+l^2)) := by
  rw [tiltCost,axisCost,noiseAxis_eq h,ellipse,←add_mul,←sub_eq_add_neg]
  rw [mul_pow,←add_mul,unitScale,inv_pow,Real.sq_sqrt (by positivity),
    ←div_eq_mul_inv,div_div,mul_comm (1+l^2)]

theorem tilt_scale (h : Centered ρ) (l d : ℝ) :
    d^2 * tiltCost ρ l = (spinDet ρ+(cross ρ-l)^2)/
      (magnetization ρ^2*((d⁻¹)^2+(l/d)^2)) := by
  rw [tilt_eq h,div_pow,inv_pow,←one_div,←add_div,←mul_div_assoc,
    ←mul_div_assoc,div_div_eq_mul_div,mul_comm (d^2)]

namespace Protocol
variable (p : Protocol n H a δ)
include p

theorem tilt_limit (hx : 0 < κ)
    (ht : Tendsto (fun k => (a k*t k/2)/scale (n k)) atTop (𝓝 κ))
    (hl : Tendsto (fun k => a k*t k/2-ℓ k) atTop (𝓝 b)) :
    Tendsto (fun k => scale (n k)^2 * tiltCost (quench (H k) (t k)) (ℓ k)) atTop
      (𝓝 (GraphCost.shape κ + (b-κ^3/2)^2/κ^2)) := by
  have hh := hl.sub (p.bias hx ht)
  have hb : Tendsto (fun k => cross (quench (H k) (t k))-ℓ k) atTop
      (𝓝 (b-κ^3/2)) := by
    apply hh.congr'
    filter_upwards with k
    rw [sub_sub_sub_cancel_left]
  have hs : Tendsto (fun k => ℓ k/scale (n k)) atTop (𝓝 κ) := by
    have hu := ht.sub (hl.div_atTop (scale_top p.size))
    rw [sub_zero] at hu
    apply hu.congr'
    filter_upwards with k
    rw [←sub_div,sub_sub_cancel]
  have hd := ((p.curve hx ht).2.2.pow 2).mul
    (((scale_top p.size).inv_tendsto_atTop.pow 2).add (hs.pow 2))
  rw [one_pow,zero_pow (by decide : 2 ≠ 0),one_mul,zero_add] at hd
  have hu := ((p.cubic_det hx ht).add (hb.pow 2)).div hd (sq_pos_of_pos hx).ne'
  rw [show GraphCost.shape κ + (b-κ^3/2)^2/κ^2 = (1+κ^6/6+(b-κ^3/2)^2)/κ^2 by
    rw [GraphCost.shape]; field_simp]
  apply hu.congr'
  filter_upwards [p.sample (p.positive_time (cubic_shear hx ht))] with k hk
  exact (tilt_scale hk.compare.centered (ℓ k) (scale (n k))).symm

theorem linear_axis (hx : 0 < κ)
    (ht : Tendsto (fun k => (a k*t k/2)/scale (n k)) atTop (𝓝 κ)) :
    Tendsto (fun k => scale (n k)^2 * tiltCost (quench (H k) (t k)) (a k*t k/2)) atTop
      (𝓝 (1/κ^2+5*κ^4/12)) := by
  rw [show 1/κ^2+5*κ^4/12 = GraphCost.shape κ + (0-κ^3/2)^2/κ^2 by
    rw [GraphCost.shape]; field_simp; ring]
  apply p.tilt_limit hx ht
  simpa only [sub_self] using tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ))

theorem corrected_axis (hx : 0 < κ)
    (ht : Tendsto (fun k => (a k*t k/2)/scale (n k)) atTop (𝓝 κ)) :
    Tendsto (fun k => scale (n k)^2 * tiltCost (quench (H k) (t k))
      (a k*t k/2-(a k*t k/2)^3/(2*particles (n k)))) atTop (𝓝 (GraphCost.shape κ)) := by
  have hu : Tendsto (fun k => a k*t k/2-
      (a k*t k/2-(a k*t k/2)^3/(2*particles (n k)))) atTop (𝓝 (κ^3/2)) := by
    apply ((ht.pow 3).div_const 2).congr'
    filter_upwards with k
    rw [sub_sub_cancel,div_pow,scale_cube,div_div,mul_comm (particles _)]
  simpa using p.tilt_limit hx ht hu

theorem fitted_axis (hx : 0 < κ)
    (ht : Tendsto (fun k => (a k*t k/2)/scale (n k)) atTop (𝓝 κ)) :
    Tendsto (fun k => scale (n k)^2 * tiltCost (quench (H k) (t k))
      (referenceCross (n k) (a k*t k/2))) atTop (𝓝 (GraphCost.shape κ)) := by
  simpa using p.tilt_limit hx ht (reference_bias p.size ht (cubic_shear hx ht))

end Protocol

end Minimum
end Squeezing.WeakAxis
