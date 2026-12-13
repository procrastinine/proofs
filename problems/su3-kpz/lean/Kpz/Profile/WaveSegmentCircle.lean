import Kpz.Profile.WaveSquareBoundary
import Mathlib.Analysis.Complex.MeanValue

/-!
# Cauchy projection of a two-sided change
-/

noncomputable section

open MeasureTheory Filter Matrix Real Metric Set
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Contour

variable {R : ℝ} {u z : ℂ} {g f : ℂ → ℂ}

def kernel (u z : ℂ) := z / (z-u)

def subtraction (u z : ℂ) := kernel u z - kernel (-1) z

lemma excludes (hu : ‖u‖ < R) (hz : z ∈ sphere 0 R) : z-u ≠ 0 :=
  sub_ne_zero.mpr fun he => hu.ne (he ▸ mem_sphere_zero_iff_norm.mp hz)

lemma kernel_continuous (hu : ‖u‖ < R) :
    ContinuousOn (kernel u) (sphere 0 R) := by
  intro z hz
  have ha : ContinuousAt (fun w : ℂ => w-u) z := continuousAt_id.sub continuousAt_const
  exact (continuousAt_id.div ha (excludes hu hz)).continuousWithinAt

lemma exterior (hf : Differentiable ℂ f) (hu : ‖u‖ < R) :
    circleAverage (fun z => kernel u z * f z⁻¹) 0 R = f 0 := by
  have hp : 0 < R := (norm_nonneg _).trans_lt hu
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  let g := fun z : ℂ => (1-u*((R:ℂ)⁻¹*z))⁻¹ * f ((R:ℂ)⁻¹*z)
  have hd : DifferentiableOn ℂ g (closedBall 0 1) := by
    have ht : Differentiable ℂ (fun z : ℂ => (R:ℂ)⁻¹*z) := differentiable_id.const_mul _
    intro z hz
    have hm : ‖u*((R:ℂ)⁻¹*z)‖ < 1 := by
      rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (by positivity))
          (norm_nonneg u))
      rw [mul_one,← div_eq_mul_inv]
      exact (div_lt_one hp).mpr hu
    have h₀ : 1-u*((R:ℂ)⁻¹*z) ≠ 0 :=
      sub_ne_zero.mpr (fun e => by rw [← e,norm_one] at hm; exact lt_irrefl _ hm)
    exact ((((ht z).const_mul u).const_sub 1).inv h₀ |>.mul
      ((hf _).comp z (ht z))).differentiableWithinAt
  have hc : DiffContOnCl ℂ g (ball 0 |(1:ℝ)|) := by
    rw [abs_one]
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ one_ne_zero]
  rw [circleAverage_eq_circleAverage_zero_one]
  calc
    _ = circleAverage (fun z : ℂ => g z⁻¹) 0 1 := by
      apply circleAverage_congr_sphere
      intro z hz
      dsimp only [kernel,g]
      have hR : ‖z‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hz
      have hz' : z ≠ 0 := norm_ne_zero_iff.mp (hR ▸ one_ne_zero)
      rw [add_zero,mul_inv]
      have hv : (R:ℂ)*z-u ≠ 0 := excludes hu (mem_sphere_zero_iff_norm.mpr
        (by rw [norm_mul,hR,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]))
      congr 1
      rw [← mul_inv,← div_eq_mul_inv,one_sub_div (mul_ne_zero hn hz'),inv_div]
    _ = circleAverage g 0 1 := circleAverage_zero_one_congr_inv
    _ = g 0 := hc.circleAverage
    _ = f 0 := by simp [g]

lemma inside (hf : Differentiable ℂ f) (hu : ‖u‖ < R) :
    circleAverage (fun z => kernel u z * f z) 0 R = f u := by
  have hp : 0 < R := (norm_nonneg _).trans_lt hu
  have hb : u ∈ ball (0:ℂ) |R| := by rwa [mem_ball_zero_iff,abs_of_pos hp]
  simpa only [kernel,sub_zero,smul_eq_mul] using
    (hf.diffContOnCl.circleAverage_smul_div hb)

end Kpz.Profile.UniformColour.Certificate.Square.Contour
