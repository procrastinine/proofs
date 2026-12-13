module

public import Squeezing.GraphEnergyClippedVariation

@[expose] public section

/-!
# Contraction and the energy cost of varying bond intensities

Averaging a centered assignment of intensities over the bonds of a
mode removes at least half of its squared norm. The singlet estimate
then controls the variation of the bond intensities themselves.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
namespace Walk
variable (p : Walk Γ)


theorem contraction (A : Mode Γ → ℝ) : 2*p.mixedVariation A ≤ volume Γ*p.variation A := by
  have hh := sum_le_sum (s:=univ) fun k _ => p.overlap_gap A k
  rw [←Finset.mul_sum,sum_sub_distrib,p.integrated] at hh
  have hm : ∑ e, p.w e * (bond A e-p.average A) = 0 := by
    simp only [mul_sub,sum_sub_distrib,←Finset.sum_mul,p.total,one_mul,average,sub_self]
  have he := pair_variance p.w (fun e => bond A e-p.average A)
  simp only [sub_sub_sub_cancel_right,hm,p.total,one_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
    sub_zero] at he
  have hv : volume Γ * (2*p.variation A) ≤
      ∑ k, ∑ e, ∑ m, p.w e*p.w m*(bond A e-bond A m)^2 * (step e k * step m k) := by
    rw [sum_comm,variation,←he,Finset.mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [sum_comm,Finset.mul_sum]
    refine sum_le_sum fun m _ => ?_
    rw [←Finset.mul_sum,mul_comm (volume Γ)]
    by_cases he : e = 0
    · simp [he,p.zero]
    by_cases hm : m = 0
    · simp [hm,p.zero]
    exact mul_le_mul_of_nonneg_left (overlap hm he)
      (mul_nonneg (mul_nonneg (p.nonneg _) (p.nonneg _)) (sq_nonneg _))
  unfold mixedVariation
  linarith only [hv,hh]

theorem mixed_pair (A : Mode Γ → ℝ) :
    ∑ k, p.rate k * p.fluctuation A k * (A k-p.average A) = volume Γ * p.variation A := by
  simp only [←p.fluctuation_sum,Finset.sum_mul]
  rw [sum_comm,variation,Finset.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e = 0
  · simp [he,p.zero]
  have ht : ∑ k, step e k * (A k-p.average A) = volume Γ * (bond A e-p.average A) := by
    simp only [mul_sub,sum_sub_distrib,←Finset.sum_mul,sum_step he,bond_pair]
  have hu := congrArg (fun x => p.w e * (bond A e-p.average A) * x) ht
  simp only [Finset.mul_sum] at hu
  exact (sum_congr rfl fun _ _ => by ring).trans (hu.trans (by ring))

theorem mixed_cost (ha : Valid A) :
    ∑ k, p.rate k * (p.fluctuation A k)^2 * (4*A k+2) ≤ 4*(volume Γ*p.variation A) := by
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (p.mixture_variance A k)
    (add_nonneg (mul_nonneg (by norm_num) (ha.nonneg k)) (by norm_num))).trans ?_
  simp only [localVariation,variation,Finset.sum_mul]
  rw [sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun e _ => ?_
  by_cases he : e = 0
  · simp [he,p.zero]
  have ht : ∑ k, step e k * (4*A k+2) ≤ 4*volume Γ := by
    simp only [mul_add,mul_left_comm (step e _) 4,sum_add_distrib,←Finset.sum_mul,
      ←Finset.mul_sum,←bond_pair,sum_step he]
    linarith only [mul_le_mul_of_nonneg_left (bond_le ha e) (vol_pos Γ).le]
  have hu := mul_le_mul_of_nonneg_left ht
    (mul_nonneg (p.nonneg e) (sq_nonneg (bond A e-p.average A)))
  rw [Finset.mul_sum] at hu
  exact (sum_congr rfl fun _ _ => by ring).trans_le (hu.trans_eq (by ring))

theorem spread (z : p.Estimate A E) :
    volume Γ*p.variation A ≤ 16*E ∧ p.mixedVariation A ≤ 8*E := by
  have hh := (z.dual (p.fluctuation A)).trans (mul_le_mul_of_nonneg_left
    (p.mixed_cost z.toValid) z.energy)
  have he (k : Mode Γ) : p.rate k * p.fluctuation A k * (p.mixture A k-A k) =
      p.rate k * (p.fluctuation A k)^2 -
        p.rate k*p.fluctuation A k * (A k-p.average A) := by
    unfold fluctuation
    ring
  simp only [he,sum_sub_distrib,p.mixed_pair] at hh
  change (p.mixedVariation A-volume Γ*p.variation A)^2 ≤ _ at hh
  have hv := p.contraction A
  suffices hu : volume Γ*p.variation A ≤ 16*E from ⟨hu,by linarith only [hv,hu]⟩
  have hn := mul_nonneg (vol_pos Γ).le (p.variation_nonneg A)
  rcases hn.eq_or_lt with hu|hu
  · linarith only [hu,z.energy]
  apply le_of_mul_le_mul_left _ hu
  have ht : volume Γ*p.variation A/2 ≤ volume Γ*p.variation A-p.mixedVariation A := by
    linarith only [hv]
  linarith only [pow_le_pow_left₀ (by positivity) ht 2,hh]

end Walk


end Squeezing.GraphEnergy.Clipped
