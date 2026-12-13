module

public import Quench.Potts.Columns.Minorization

/-!
# Detecting a spatial gap from two quantum partition sums

At any circumference the excess of the squared partition sum divided
by the doubled-ring partition sum over one controls the spectral tail
on a fine enough time mesh, with arbitrarily small slack. At fixed
temperature this ratio tends to zero as the circumference grows.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench

open Matrix Filter Topology

namespace Heat

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}

def traceRatio (A : Matrix X X ℝ) (n : ℕ) := trace (A^n)^2 / trace (A^(2*n)) - 1

namespace Peak

variable (P : Peak A)
include P

theorem original_pos (n : ℕ) : 0 < trace (A^n) := by
  rw [P.original]
  exact mul_pos (pow_pos P.high_pos _) (P.trace_pos n)

theorem ratio_nonneg_trace (n : ℕ) : 0 ≤ traceRatio A n := by
  rw [traceRatio, sub_nonneg, le_div_iff₀ (P.original_pos _), one_mul,
    two_mul, pow_add, sq]
  exact (P.gram.pow n).trace_pair (P.gram.pow n)

theorem excess_le_ratio (n : ℕ) : P.excess n ≤ traceRatio A n := by
  refine P.criterion (P.ratio_nonneg_trace n) ?_
  rw [traceRatio, add_sub_cancel, div_mul_cancel₀ _ (P.original_pos _).ne']

end Peak

end Heat

namespace Potts.Spatial

variable (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] {t u β r : ℝ} {n : ℕ}

def ratio (e β : ℝ) (n : ℕ) := ring C e β n ^ 2 / ring C e β (2*n) - 1

theorem ratio_le_iff (e β r : ℝ) (n : ℕ) :
    ratio C e β n ≤ r ↔ ring C e β n ^ 2 ≤ (1+r) * ring C e β (2*n) := by
  rw [ratio, sub_le_iff_le_add, add_comm r, div_le_iff₀ (ring_pos C _ _ _)]

theorem ratio_lt_iff (e β r : ℝ) (n : ℕ) :
    ratio C e β n < r ↔ ring C e β n ^ 2 < (1+r) * ring C e β (2*n) := by
  rw [ratio, sub_lt_iff_lt_add, add_comm r, div_lt_iff₀ (ring_pos C _ _ _)]

theorem ratio_limit (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ) (hn : 0 < n) :
    Tendsto (fun k => Heat.traceRatio (transfer C e t u k) n)
      atTop (𝓝 (ratio C e (t+u) n)) :=
  (((ring_limit C ht hu e hn).pow 2).div
    (ring_limit C ht hu e (Nat.mul_pos (by decide) hn))
    (ring_pos C _ _ _).ne').sub_const 1

theorem ratio_nonneg (hβ : 0 ≤ β) (e : ℝ) (hn : 0 < n) : 0 ≤ ratio C e β n := by
  have h := ratio_limit C hβ le_rfl e hn
  rw [add_zero] at h
  refine ge_of_tendsto' h fun k => ?_
  obtain ⟨P⟩ := peak C hβ le_rfl e k
  exact P.ratio_nonneg_trace _

theorem detect (hβ : 0 ≤ β) (e : ℝ) (hr : 0 < r) :
    ∀ᶠ n in atTop, ratio C e β n < r := by
  let R := Real.exp (q C * β)
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) hβ)
  have hx : 0 ≤ 1-R⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hR)
  have hy : 1-R⁻¹ < 1 := sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans_le hR))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hx hy
  have hq : Tendsto (fun n : ℕ => (1 + (1-R⁻¹)^n * (R-1))^2) atTop (𝓝 1) := by
    simpa using ((ht.mul_const (R-1)).const_add 1).pow 2
  obtain ⟨k,hk⟩ := eventually_atTop.1
    (hq.eventually (gt_mem_nhds (show (1 : ℝ) < 1+r from lt_add_of_pos_right _ hr)))
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  obtain _|n := n
  · omega
  refine (ratio_lt_iff C e β r _).mpr ((partitions C hβ e n).trans_lt ?_)
  exact mul_lt_mul_of_pos_right (hk n (by omega)) (ring_pos C _ _ _)

theorem ratio_tendsto (hβ : 0 ≤ β) (e : ℝ) :
    Tendsto (ratio C e β) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_,fun b hb => detect C hβ e hb⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ha.trans_le (ratio_nonneg C hβ e hn)

end Potts.Spatial

end Quench
