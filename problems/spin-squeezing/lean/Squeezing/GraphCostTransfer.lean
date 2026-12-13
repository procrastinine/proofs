module

public import Squeezing.PairCrossover
public import Squeezing.MixedOptimalTangent

@[expose] public section

/-!
# From a spin-action bound to a comparison of physical readouts

Write the reference twist as s/N. The perturbation is allowed to change
the unnormalized spin actions by order |s| R. A real orthogonal projection
onto the conserved charge then controls the square root of the residual
variance, including at times when the two large covariance terms cancel.
-/

noncomputable section
namespace Squeezing.GraphCost

open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
open Filter
open scoped Topology

/-- The scale R includes the fixed conversion between physical time and
the twist parameter. A change in spin length can add a time-independent
contrast error. Its coefficient κ defaults to zero. -/
structure Transfer {n : ℕ} (ρ : Op (n+2)) (s R : ℝ) (κ : ℝ := 0) : Prop where
  comparison : Comparison ρ s 0 (|s| *R/Real.sqrt (particles n))
  contrast_bound : |magnetization ρ - polarization n 1 (s/particles n)| ≤
    |s| *R/particles n + κ*(R/Real.sqrt (particles n))

variable {n : ℕ} {ρ : Op (n+2)} {s R : ℝ}

namespace Transfer

theorem of_vectors_with {κ : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (hc : Centered ρ) (z y y₀ : V) (hz : ‖z‖ = 1)
    (hy : ‖y‖^2 = secondY ρ) (hb : fit z y = cross ρ)
    (hv : ‖y₀‖^2 = 1 + Mixed.excess n 1 (s/particles n))
    (hs : fit z y₀ = Mixed.shear n 1 (s/particles n))
    (he : ‖y-y₀‖ ≤ |s| *R/Real.sqrt (particles n))
    (hp : |magnetization ρ - polarization n 1 (s/particles n)| ≤
      |s| *R/particles n + κ*(R/Real.sqrt (particles n))) :
    Transfer ρ s R κ :=
  ⟨Comparison.of_vectors hc z y y₀ 0 hz hy hb hv hs (by simp [fit]) (by simp [fit])
    (by simp) (by simpa using he),hp⟩

theorem of_vectors {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (hc : Centered ρ) (z y y₀ : V) (hz : ‖z‖ = 1)
    (hy : ‖y‖^2 = secondY ρ) (hb : fit z y = cross ρ)
    (hv : ‖y₀‖^2 = 1 + Mixed.excess n 1 (s/particles n))
    (hs : fit z y₀ = Mixed.shear n 1 (s/particles n))
    (he : ‖y-y₀‖ ≤ |s| *R/Real.sqrt (particles n))
    (hp : |magnetization ρ - polarization n 1 (s/particles n)| ≤ |s| *R/particles n) :
    Transfer ρ s R :=
  of_vectors_with hc z y y₀ hz hy hb hv hs he (by simpa using hp)

theorem contrast (h : Transfer ρ s R) :
    |magnetization ρ - polarization n 1 (s/particles n)| ≤ |s| *R/particles n := by
  simpa using h.contrast_bound

variable {κ : ℝ}

theorem centered (h : Transfer ρ s R κ) : Centered ρ := h.comparison.centered

theorem residual (h : Transfer ρ s R κ) :
    |Real.sqrt (spinDet ρ) - Real.sqrt (determinant n 1 (s/particles n))| ≤
      |s| *R/Real.sqrt (particles n) := by
  simpa using h.comparison.residual

theorem cross_le (h : Transfer ρ s R κ) :
    |cross ρ| ≤ |s| *(1+R/Real.sqrt (particles n)) := by
  rw [mul_add,mul_one,←mul_div_assoc]
  linarith only [shear_bound n s,h.comparison.shear,
    abs_sub_abs_le_abs_sub (cross ρ) (Mixed.shear n 1 (s/particles n))]

/-- Spin uncertainty gives a lower bound at short times even when the
error in the square root of the residual variance is not small. -/
theorem cost_lower (h : Transfer ρ s R κ) (hp : magnetization ρ ≠ 0) :
    1 ≤ cost ρ * (2 + (s*(1+R/Real.sqrt (particles n)))^2) := by
  have ht := h.centered.trial_positive hp
  have hc := h.centered.cost_positive hp
  have hl : 1 ≤ trialCost ρ*(1+cross ρ^2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hp)
    rw [mul_one,mul_left_comm,Centered.trial_identity hp]
    exact h.centered.det_lower
  have hv := pow_le_pow_left₀ (abs_nonneg _) h.cross_le 2
  rw [sq_abs,mul_pow,sq_abs,←mul_pow] at hv
  have hi := h.centered.trial_le hp
  apply le_of_mul_le_mul_left _ ht
  linear_combination hi + cost ρ * hl + trialCost ρ * cost ρ * hv

end Transfer

theorem root_scale (n : ℕ) : Real.sqrt (particles n) = scale n * Real.sqrt (scale n) := by
  have := scale_positive n
  rw [←scale_cube,show scale n ^ 3 = scale n ^ 2 * scale n by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq this.le]

theorem sixth (n : ℕ) : Real.sqrt (scale n) = particles n ^ (1/6:ℝ) := by
  rw [Real.sqrt_eq_rpow,scale,←Real.rpow_mul (size_pos n).le]
  norm_num

theorem bending_eq (n : ℕ) (s : ℝ) : bending n s = (s/scale n)^6/6 := by
  rw [bending,←scale_cube,div_pow,←pow_mul]
  ring

theorem bending_dominates (n : ℕ) (s : ℝ) :
    |s|/scale n ≤ 3*Real.sqrt (prediction n s 0) ∧
    (|s|/scale n)^3 ≤ 3*Real.sqrt (prediction n s 0) := by
  have hn := scale_positive n
  have hp := prediction_pos n s (le_refl 0)
  have hh : (|s|/scale n)^6 = (s/scale n)^6 := by
    rw [div_pow,div_pow,Even.pow_abs (by decide : Even (6:ℕ))]
  have ht : (|s|/scale n)^3 ≤ 3*Real.sqrt (prediction n s 0) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [←pow_mul,mul_pow,Real.sq_sqrt hp.le,prediction,bending_eq,hh]
    linarith only [show 0 ≤ (s/scale n)^6 by positivity]
  refine ⟨?_,ht⟩
  by_cases hu : |s|/scale n ≤ 1
  · refine hu.trans ?_
    have hi := Real.sqrt_le_sqrt (prediction_lower n s 0)
    rw [add_zero,Real.sqrt_one] at hi
    linarith only [hi]
  exact (le_self_pow₀ (le_of_not_ge hu) (by decide : 3 ≠ 0)).trans ht

theorem perturbation_bound (n : ℕ) (s R : ℝ) :
    |s| *R/Real.sqrt (particles n)/Real.sqrt (prediction n s 0) ≤
      3*(|R|/Real.sqrt (scale n)) := by
  have := scale_positive n
  have := prediction_pos n s (le_refl 0)
  have hh := (bending_dominates n s).1
  rw [root_scale]
  field_simp
  rw [div_le_iff₀ (scale_positive n)] at hh
  linear_combination |s| * le_abs_self R + |R| * hh

theorem perturbation_late (n : ℕ) {s : ℝ} (hs : s ≠ 0) (R : ℝ) :
    |s| *R/Real.sqrt (particles n)/Real.sqrt (prediction n s 0) ≤
      3*(|R|/Real.sqrt (scale n))/(s/scale n)^2 := by
  have hn := scale_positive n
  have hp := prediction_pos n s (le_refl 0)
  have hh := (bending_dominates n s).2
  rw [root_scale]
  rw [div_pow,div_le_iff₀ (by positivity)] at hh
  rw [←sq_abs (s/scale n),abs_div,abs_of_pos hn]
  field_simp
  linear_combination |s|^3 * le_abs_self R + |R| * hh

end Squeezing.GraphCost
