module

public import Quench.Potts.ColumnRatio
public import Quench.Potts.Rectangles.BulkPartition

/-!
# Monotonicity of the partition-sum gap test

Log convexity in the circumference implies monotonicity of the ratio
on all positive integer sizes. At a multiple of a tested size the
finite transfer gives a stronger geometric estimate.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Spatial

open Matrix Filter Topology

variable (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
  (e : ℝ) {β : ℝ} {n m : ℕ}

theorem successive (hβ : 0 ≤ β) (hn : 0 < n) (hm : n ≤ m) :
    ring C e β (n+1) / ring C e β n ≤ ring C e β (m+1) / ring C e β m := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine ih.trans ?_
    rw [div_le_div_iff₀ (ring_pos C _ _ _) (ring_pos C _ _ _), ← sq, mul_comm _ (ring C e β m)]
    exact ring_log_convex C e hβ (hn.trans_le hm)

theorem ratio_step (hβ : 0 ≤ β) (hn : 0 < n) :
    ratio C e β (n+1) ≤ ratio C e β n := by
  have h₁ := successive C e hβ hn (show n ≤ 2*n by omega)
  have h₂ := successive C e hβ hn (show n ≤ 2*n+1 by omega)
  have hp := div_pos (ring_pos C e β (n+1)) (ring_pos C e β n)
  have h := mul_le_mul h₂ h₁ hp.le (hp.le.trans h₂)
  rw [← sq, div_pow, div_mul_div_cancel₀ (ring_pos C _ _ _).ne',
    div_le_div_iff₀ (pow_pos (ring_pos C _ _ _) _) (ring_pos C _ _ _)] at h
  rw [ratio,ratio, sub_le_sub_iff_right, div_le_div_iff₀ (ring_pos C _ _ _) (ring_pos C _ _ _),
    Nat.mul_succ, mul_comm (ring C e β n ^ 2)]
  exact h

theorem ratio_antitone (hβ : 0 ≤ β) (hn : 0 < n) (hm : n ≤ m) :
    ratio C e β m ≤ ratio C e β n := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (ratio_step C e hβ (hn.trans_le hm)).trans ih

theorem ratio_geometric (hβ : 0 ≤ β) (hn : 0 < n) (hm : n ≤ m) :
    ratio C e β m ≤ (1 + ratio C e β n ^ (m/n))^2 - 1 := by
  have h₁ := ratio_limit C hβ le_rfl e hn
  have h₂ := ratio_limit C hβ le_rfl e (hn.trans_le hm)
  rw [add_zero] at h₁ h₂
  refine le_of_tendsto_of_tendsto' h₂
    ((((h₁.pow _).const_add _).pow _).sub_const _) fun k => ?_
  obtain ⟨P⟩ := peak C hβ le_rfl e k
  rw [Heat.traceRatio, sub_le_sub_iff_right, div_le_iff₀ (P.original_pos _)]
  exact P.partitions (P.excess_bound (P.excess_le_ratio n) hn hm)

theorem ratio_shift (E β : ℝ) (n : ℕ) : ratio C e β n = ratio C E β n := by
  have he (e : ℝ) : ring C e β n ^ 2 / ring C e β (2*n) =
      ring C 0 β n ^ 2 / ring C 0 β (2*n) := by
    have hw (m : ℕ) : ring C e β m = Real.exp (β * (m*e)) * ring C 0 β m := by
      rw [ring_shift C e 0, ring_shift C 0 0]
      simp
    rw [hw, hw, mul_pow, ← Real.exp_nat_mul, Nat.cast_mul,
      Nat.cast_ofNat, show (2:ℝ) * (β * (n*e)) = β * (2*n*e) by ring,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rw [ratio, ratio, he e, he E]

end Quench.Potts.Spatial
