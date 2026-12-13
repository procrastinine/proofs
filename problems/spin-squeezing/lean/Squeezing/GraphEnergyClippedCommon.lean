module

public import Squeezing.GraphEnergyClippedContraction

@[expose] public section

/-!
# Uniform comparison to the common bond average

The dual estimate tests against a scalar reference. If this reference
is at least one quarter, as in the equatorial quench, the estimate
also controls squared differences of square roots.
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


def expense (A h : Mode Γ → ℝ) :=
  ∑ k, p.rate k * (h k)^2 * (4*A k+2)

theorem expense_le (ha : Valid A) (h : Mode Γ → ℝ) :
    2*(∑ k, p.rate k * (h k)^2) ≤ p.expense A h := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg (by norm_num)
    (ha.nonneg k))) (mul_nonneg (p.rate_nonneg _) (sq_nonneg _))

theorem expense_nonneg (ha : Valid A) (h : Mode Γ → ℝ) : 0 ≤ p.expense A h :=
  le_trans (mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => mul_nonneg (p.rate_nonneg _) (sq_nonneg _))) (p.expense_le ha h)

theorem common_dual (z : p.Estimate A E) (h : Mode Γ → ℝ) :
    (∑ k, p.rate k * h k * (p.average A-A k))^2 ≤ 9*E*p.expense A h := by
  let f := p.fluctuation A
  have hu : (∑ k, p.rate k * (h k*f k))^2 ≤ 4*E*p.expense A h := by
    have ht := weighted_cauchy p.rate_nonneg h f
    refine ht.trans ?_
    have hn : 0 ≤ ∑ k, p.rate k * (h k)^2 :=
      sum_nonneg fun _ _ => mul_nonneg (p.rate_nonneg _) (sq_nonneg _)
    change _ * p.mixedVariation A ≤ _
    apply (mul_le_mul_of_nonneg_left (p.spread z).2 hn).trans
    linarith only [mul_le_mul_of_nonneg_left (p.expense_le z.toValid h) z.energy]
  have he (k : Mode Γ) : p.rate k * h k * (p.average A-A k) =
      p.rate k * h k * (p.mixture A k-A k) - p.rate k * (h k*f k) := by
    unfold f fluctuation
    ring
  simp only [he,sum_sub_distrib]
  have hh := z.dual h
  change _ ≤ E * p.expense A h at hh
  linarith only [hu,hh,sq_nonneg (2*(∑ k, p.rate k*h k*(p.mixture A k-A k)) +
    ∑ k, p.rate k*(h k*f k))]

theorem common_residual (z : p.Estimate A E) :
    ∑ k, p.rate k * (p.average A - A k)^2/(4*A k+2) ≤ 9*E := by
  let h := fun k => (p.average A-A k)/(4*A k+2)
  have he (k : Mode Γ) : p.rate k * h k * (p.average A - A k) =
      p.rate k * (p.average A - A k)^2/(4*A k+2) := by
    unfold h
    ring
  have hf (k : Mode Γ) : p.rate k * (h k)^2 * (4*A k+2) =
      p.rate k * (p.average A - A k)^2/(4*A k+2) := by
    have hk := z.nonneg k
    unfold h
    field_simp
  have hi := p.common_dual z h
  simp only [expense,he,hf] at hi
  rw [sq] at hi
  by_contra! hc
  exact hc.not_ge (le_of_mul_le_mul_right hi ((mul_nonneg (by norm_num) z.energy).trans_lt hc))

theorem average_le (ha : Valid A) : p.average A ≤ 1/2 := by
  refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (bond_le ha e) (p.nonneg e)).trans_eq ?_
  rw [←sum_mul,p.total,one_mul]


theorem common_root (z : p.Estimate A E) (ha : 1/4 ≤ p.average A) :
    ∑ k, p.rate k * (Real.sqrt (p.average A) - Real.sqrt (A k))^2 ≤ 72*E := by
  have he (k : Mode Γ) :
      p.rate k * (Real.sqrt (p.average A) - Real.sqrt (A k))^2 ≤
        8 * (p.rate k * (p.average A - A k)^2/(4*A k+2)) := by
    have hk := z.nonneg k
    have hu : 4*A k+2 ≤ 8*(Real.sqrt (p.average A)+Real.sqrt (A k))^2 := by
      rw [add_sq,Real.sq_sqrt hk,Real.sq_sqrt (by linarith only [ha] : 0 ≤ p.average A)]
      linarith only [ha,hk,mul_nonneg (Real.sqrt_nonneg (p.average A)) (Real.sqrt_nonneg (A k))]
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hu (mul_nonneg (p.rate_nonneg _) (sq_nonneg _))).trans_eq ?_
    have hv : (Real.sqrt (p.average A)-Real.sqrt (A k)) *
        (Real.sqrt (p.average A)+Real.sqrt (A k)) = p.average A-A k := by
      rw [mul_comm,←sq_sub_sq,Real.sq_sqrt hk,Real.sq_sqrt (by linarith only [ha] : 0 ≤ p.average A)]
    rw [←hv]
    ring
  refine (sum_le_sum fun k _ => he k).trans ?_
  rw [←Finset.mul_sum]
  linarith only [p.common_residual z]

end Walk


end Squeezing.GraphEnergy.Clipped
