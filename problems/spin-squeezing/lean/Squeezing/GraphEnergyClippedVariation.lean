module

public import Squeezing.GraphEnergyClippedCoercive

@[expose] public section

/-!
# Comparing the bond means with their common average

The overlap of any two bond symbols gives a uniform contraction on
centered bond means. This avoids a worst-bond estimate and gives a
weighted norm bound on the entire charge structure factor.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}


theorem pair_variance {ι : Type} [Fintype ι] (w f : ι → ℝ) :
    ∑ i, ∑ j, w i*w j*(f i-f j)^2 =
      2*((∑ i, w i)*(∑ i, w i*(f i)^2) - (∑ i, w i*f i)^2) := by
  have he (i j : ι) : w i*w j*(f i-f j)^2 =
      (w i*(f i)^2)*w j - 2*(w i*f i)*(w j*f j) + w i*(w j*(f j)^2) := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul]
  ring

namespace Walk
variable (p : Walk Γ)

def variation (A : Mode Γ → ℝ) := ∑ e, p.w e * (bond A e - p.average A)^2

def localVariation (A : Mode Γ → ℝ) (k : Mode Γ) :=
  ∑ e, p.w e * step e k * (bond A e - p.average A)^2

def fluctuation (A : Mode Γ → ℝ) (k : Mode Γ) := p.mixture A k - p.average A

def mixedVariation (A : Mode Γ → ℝ) := ∑ k, p.rate k * (p.fluctuation A k)^2

theorem variation_nonneg (A : Mode Γ → ℝ) : 0 ≤ p.variation A :=
  sum_nonneg fun _ _ => mul_nonneg (p.nonneg _) (sq_nonneg _)

theorem fluctuation_sum (A : Mode Γ → ℝ) (k : Mode Γ) :
    ∑ e, p.w e * step e k * (bond A e-p.average A) = p.rate k * p.fluctuation A k := by
  rw [fluctuation,mul_sub,p.mixture_eq]
  simp only [mul_sub,sum_sub_distrib,←Finset.sum_mul,rate]

theorem mixture_variance (A : Mode Γ → ℝ) (k : Mode Γ) :
    p.rate k * (p.fluctuation A k)^2 ≤ p.localVariation A k := by
  by_cases h : p.rate k = 0
  · rw [h,zero_mul]
    exact sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (p.nonneg _) (step_nonneg _ _)) (sq_nonneg _)
  have hu := weighted_square (fun e => mul_nonneg (p.nonneg e) (step_nonneg e k))
    (fun e => bond A e - p.average A)
  rw [p.fluctuation_sum] at hu
  change (p.rate k * _)^2 ≤ p.rate k * p.localVariation A k at hu
  refine le_of_mul_le_mul_left ?_ ((p.rate_nonneg k).lt_of_ne (Ne.symm h))
  linarith only [hu]

theorem integrated (A : Mode Γ → ℝ) :
    ∑ k, p.localVariation A k = volume Γ * p.variation A := by
  rw [variation,Finset.mul_sum]
  simp only [localVariation]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e = 0
  · simp [he,p.zero]
  rw [←Finset.sum_mul,←Finset.mul_sum,sum_step he]
  ring

theorem overlap_gap (A : Mode Γ → ℝ) (k : Mode Γ) :
    ∑ e, ∑ m, p.w e*p.w m*(bond A e-bond A m)^2 * (step e k * step m k) ≤
      4*(p.localVariation A k-p.rate k*(p.fluctuation A k)^2) := by
  have he := pair_variance (fun e => p.w e*step e k) (fun e => bond A e-p.average A)
  simp only [sub_sub_sub_cancel_right] at he
  rw [p.fluctuation_sum] at he
  change _ = 2*(p.rate k * p.localVariation A k - (p.rate k*p.fluctuation A k)^2) at he
  have hv := mul_le_mul_of_nonneg_right (p.rate_le k)
    (sub_nonneg.mpr (p.mixture_variance A k))
  refine (le_of_eq (sum_congr rfl fun e _ => sum_congr rfl fun m _ => ?_)).trans
    (he.le.trans ?_)
  · ring
  linarith only [hv]

end Walk


end Squeezing.GraphEnergy.Clipped
