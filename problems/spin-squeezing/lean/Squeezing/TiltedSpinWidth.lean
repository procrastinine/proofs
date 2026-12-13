module

public import Squeezing.TiltedSpinComparison

@[expose] public section

/-!
# Normalization of the cubic residual

Scaling by the square root of the predicted variance treats bounded
and diverging curvature in the same argument. Both the constant
coefficient and the cubic coefficient are bounded after this scaling.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry TowerIdentity
open Velocity hiding rms
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ H : ∀ i, Op (n i)} {B : ℕ → ℝ}
  {t r c w E : ℕ → ℝ} {v : ℝ}

theorem inv_width (hv : 0 < v) (c : ℝ) :
    |(width v c)⁻¹| ≤ (Real.sqrt v)⁻¹ := by
  rw [abs_of_pos (inv_pos.mpr (width_pos hv c))]
  rw [←one_div,←one_div]
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hv)
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (show 0 ≤ 6*c^2*v^3 by positivity))

theorem ratio_width (hv : 0 < v) (c : ℝ) :
    |c/width v c| ≤ (Real.sqrt (6*v^3))⁻¹ := by
  have hp := width_pos hv c
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) hp.le).mp
  rw [width_sq hv,mul_pow,sq_abs,Real.sq_sqrt (by positivity)]
  linarith only [hv]

theorem bounded_product_zero {x y : ℕ → ℝ} {C : ℝ}
    (hx : Tendsto x atTop (𝓝 0)) (hy : ∀ i, |y i| ≤ C) :
    Tendsto (fun i => x i*y i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hh := hx.abs.mul_const C
  rw [abs_zero,zero_mul] at hh
  exact squeeze_zero (fun _ => abs_nonneg _) (fun i => by
    rw [Function.comp_apply,abs_mul]; exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)) hh

theorem width_div_zero (hv : 0 < v) (c : ℕ → ℝ) {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun i => x i/width v (c i)) atTop (𝓝 0) := by
  simp only [div_eq_mul_inv]
  exact bounded_product_zero hx (fun i => inv_width hv (c i))

theorem width_mul_zero (hv : 0 < v) (c : ℕ → ℝ) {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun i => x i*(c i/width v (c i))) atTop (𝓝 0) :=
  bounded_product_zero hx (fun i => ratio_width hv (c i))

theorem width_variance (hv : 0 < v) (c : ℕ → ℝ) {x y : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 v)) (hy : Tendsto y atTop (𝓝 (6*v^3))) :
    Tendsto (fun i => (x i+c i^2*y i)/(width v (c i))^2) atTop (𝓝 1) := by
  have h₁ := hx.sub_const v
  have h₂ := hy.sub_const (6*v^3)
  rw [sub_self] at h₁ h₂
  have hh := ((width_div_zero hv c (width_div_zero hv c h₁)).add
    (width_mul_zero hv c (width_mul_zero hv c h₂))).const_add 1
  rw [zero_add,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  have hp := width_pos hv (c i)
  field_simp
  linarith only [width_sq hv (c i)]

end Squeezing.TiltedSpin
