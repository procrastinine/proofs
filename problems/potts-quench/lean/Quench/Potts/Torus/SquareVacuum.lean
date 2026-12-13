module

public import Quench.Potts.Torus.SquareNormalization

/-!
# Bulk-normalized square vacuum and tori

Under calibration the vacuum free energy determines the precise
power cost of shortening two periods. The limiting statement permits
all colour sets and any value of the scaled rate limit.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Real Filter Topology Cubic

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n m : ℕ} {l d : ℝ} {P : Bulk l} (D : Calibrated C P)

def growth (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (P : Bulk l) (n : ℕ) :=
  vacuum (ringVacuum C n) (scale P) (bond l)

include D

theorem growth_pos (n : ℕ) : 0 < growth C P n :=
  vacuum_pos _ (scale_pos P D.ang D.acute) (bond_pos D.ang D.acute)

theorem growth_upper (hn : 0 < n) (m : ℕ) :
    growth C P n ^ m ≤ exp (penalty C * m / n) := by
  rw [growth, vacuum_bare _ P D.ang D.acute]
  exact D.centre_upper _ hn m

theorem growth_limit
    (h : Tendsto (fun n : ℕ => -(n:ℝ) * (ringVacuum C n).line.rate P) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => n * log (growth C P n)) atTop (𝓝 d) := by
  have he : Tendsto (fun n : ℕ => n *
      (log (growth C P n) + (ringVacuum C n).line.rate P)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ cubic_vanish
    filter_upwards [eventually_gt_atTop 0, (small_inverse 1).eventually
      (gt_mem_nhds (radius_pos 0))] with n hn hr
    rw [growth, vacuum_bare _ P D.ang D.acute, norm_mul, norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (D.vacuum_centre _ hn hr.le) (Nat.cast_nonneg _)
  simpa only [zero_add, mul_add, neg_mul, add_neg_cancel_right] using he.add h

theorem unmarked_lower (n m : ℕ) :
    growth C P n ^ m ≤ unmarked C (scale P) (bond l) n m :=
  vacuum_lower _ _ (bond_dual D) (bond_pos D.ang D.acute) m

theorem unmarked_shorten (hn : 0 < n) {k : ℕ} (h : k ≤ m) :
    unmarked C (scale P) (bond l) n m ≤
      exp (penalty C * (m-k : ℕ) / n) * unmarked C (scale P) (bond l) n k := by
  let g := gram n (scale P) (bond_dual D)
  rw [unmarked,unmarked,g.power_trace,g.power_trace,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  conv_lhs => rw [← Nat.sub_add_cancel h, pow_add]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (g.root_nonneg i)
    (transfer_largest (ringVacuum C n) _ (bond_dual D) (bond_pos D.ang D.acute) i)
    (m-k)).trans (growth_upper D hn (m-k))) (pow_nonneg (g.root_nonneg i) k)

theorem unmarked_swap (hn : 0 < n) (hm : 0 < m) :
    unmarked C (scale P) (bond l) n m = unmarked C (scale P) (bond l) m n := by
  rw [trace_bulk D,trace_bulk D,rectangle_rotate C P hn hm]

theorem square_bounded (H : TorusBound C P) :
    ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ, 0 < n → unmarked C (scale P) (bond l) n n ≤ U := by
  let z := unmarked C (scale P) (bond l) 1 1
  let U := exp (penalty C) * (exp (penalty C) *
    (exp (H.growth + H.growth) * H.bound))
  refine ⟨max z U,lt_of_lt_of_le (show 0 < U by
    have := H.bound_pos
    unfold U
    positivity) (le_max_right _ _),fun n hn => ?_⟩
  by_cases h : n = 1
  · subst n
    exact le_max_left _ _
  apply le_trans _ (le_max_right _ _)
  obtain ⟨k, hk, hk', he⟩ : ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ n ≤ k+1 ∧ Even k :=
    ⟨2*(n/2),by omega,by omega,by omega,even_two_mul _⟩
  have he₁ {s : ℕ} (hs : 0 < s) :
      unmarked C (scale P) (bond l) s n ≤
        exp (penalty C) * unmarked C (scale P) (bond l) s k := by
    refine (unmarked_shorten D hs hk').trans (mul_le_mul_of_nonneg_right ?_
      ((pow_pos (growth_pos D s) k).le.trans (unmarked_lower D s k)))
    rw [exp_le_exp,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show n-k ≤ s by omega))
      (penalty_nonneg C)
  refine (he₁ hn).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [unmarked_swap D hn hk]
  refine (he₁ hk).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [trace_bulk D]
  have ht := H.estimate hk hk he.2 he.2 (1/2) (by norm_num)
    (by norm_num; exact H.positive.le)
  rwa [mul_div_cancel_right₀ _ (show (k:ℝ) ≠ 0 by positivity)] at ht

end Quench.Potts.SpinTorus
