import Kpz.ThermalState.BlockScale

/-!
# The renewal equation and the mass remaining in the length law

We index a block of length `j+1` by `j`. The normalized partition
sequence converges to a positive constant. Applying the renewal
equation at late times bounds every finite partial sum of the
proposed length weights by one. The error in the same convergence
provides an estimate for the remaining mass.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

/-- A scalar renewal equation. The length weights start at the
singleton and `u n` is the total weight of decompositions of length
`n`, so `u 0 = 1`. -/
structure Law where
  w : ℕ → ℝ
  u : ℕ → ℝ
  c : ℝ
  K : ℝ
  ρ : ℝ
  wpos : ∀ n, 0 < w n
  upos : ∀ n, 0 < u n
  start : u 0 = 1
  step : ∀ n, u (n+1) = w n + ∑ j ∈ range n, w j * u (n-j)
  cpos : 0 < c
  bound : 0 ≤ K
  rate : 0 < ρ
  small : ρ < 1
  error : ∀ n, |u n - c| ≤ K * ρ^n

namespace Law
variable (L : Law)

/-- The probability not yet accounted for by lengths at most `n`. -/
def survival (n : ℕ) := 1 - ∑ i ∈ range n, L.w i

theorem initial : L.survival 0 = 1 := by simp [survival]

theorem decrease (n : ℕ) : L.survival (n+1) = L.survival n - L.w n := by
  rw [survival, survival, sum_range_succ, sub_add_eq_sub_sub]

theorem converges : Tendsto L.u atTop (𝓝 L.c) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one L.rate.le L.small).const_mul L.K
  rw [mul_zero] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => by rw [Real.norm_eq_abs]; exact L.error i) h

theorem survival_nonneg (n : ℕ) : 0 ≤ L.survival n := by
  have ht : Tendsto (fun m => ∑ j ∈ range n, L.w j * L.u (m-j))
      atTop (𝓝 (∑ j ∈ range n, L.w j * L.c)) :=
    tendsto_finsetSum _ fun i _ => (L.converges.comp (tendsto_sub_atTop_nat i)).const_mul _
  have h : (∑ j ∈ range n, L.w j * L.c) ≤ L.c := by
    apply le_of_tendsto_of_tendsto ht (L.converges.comp (tendsto_add_atTop_nat 1))
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [Function.comp_apply, L.step]
    refine le_add_of_nonneg_of_le (L.wpos m).le ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono hm)
      (fun j _ _ => mul_nonneg (L.wpos j).le (L.upos _).le)
  rw [← Finset.sum_mul] at h
  rw [survival, sub_nonneg]
  exact le_of_mul_le_mul_right (h.trans_eq (one_mul _).symm) L.cpos

theorem remainder_identity (n : ℕ) :
    L.c * L.survival n = L.w n + (L.c - L.u (n+1)) +
      ∑ j ∈ range n, L.w j * (L.u (n-j) - L.c) := by
  simp only [survival, L.step, mul_sub, sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem remainder_bound (n : ℕ) :
    L.c * L.survival n ≤ L.w n + L.K * L.ρ^n +
      L.K * ∑ j ∈ range n, L.w j * L.ρ^(n-j) := by
  have hd : L.c - L.u (n+1) ≤ L.K * L.ρ^n := by
    refine (le_abs_self _).trans ?_
    rw [abs_sub_comm]
    refine (L.error _).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one L.rate.le L.small.le (Nat.le_succ n)) L.bound
  rw [L.remainder_identity, Finset.mul_sum]
  refine add_le_add (add_le_add le_rfl hd) (sum_le_sum fun j _ => ?_)
  rw [mul_left_comm L.K]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (L.error _)) (L.wpos _).le

end Law

variable {d : ℕ} [NeZero d] (η : Kpz.Setting.Bond d) (β : ℝ)
  (S : Scale (Z η β))

/-- An interval of length `n+1` contributes one activity and its
single-block mass, divided by the exponential growth factor. -/
def lengthWeight (n : ℕ) := activity η β * mass η β n / S.Λ^(n+1)

/-- Total weight of a free interval with prescribed endpoints. -/
def renewal : ℕ → ℝ
  | 0 => 1
  | n+1 => activity η β * Z η β (n+1) / S.Λ^(n+1)

theorem renewal_step (n : ℕ) :
    renewal η β S (n+1) = lengthWeight η β S n +
      ∑ j ∈ range n, lengthWeight η β S j * renewal η β S (n-j) := by
  rw [renewal, trace_decompose, mul_add, add_div, ← mul_assoc, Finset.mul_sum, lengthWeight]
  congr 1
  rw [Finset.sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hm : renewal η β S (n-j) = activity η β * Z η β (n-j) / S.Λ^(n-j) := by
    cases e : n-j with
    | zero => omega
    | succ k => rfl
  rw [lengthWeight, hm, div_mul_div_comm, ← pow_add, show j+1+(n-j) = n+1 by omega]
  ring

/-- The canonical renewal equation for a finite-temperature chain. -/
def law : Law where
  w := lengthWeight η β S
  u := renewal η β S
  c := activity η β * S.c
  K := |1 - activity η β * S.c| + activity η β * S.K
  ρ := S.ρ
  wpos n := div_pos (mul_pos (activity_pos _ _) (mass_pos _ _ _)) (pow_pos S.growth _)
  upos n := by
    cases n with
    | zero => exact zero_lt_one
    | succ n => exact div_pos (mul_pos (activity_pos _ _) (Z_pos _ _ _)) (pow_pos S.growth _)
  start := rfl
  step := renewal_step η β S
  cpos := mul_pos (activity_pos _ _) S.limit_pos
  bound := add_nonneg (abs_nonneg _) (mul_nonneg (activity_pos _ _).le S.bound_pos)
  rate := S.rate
  small := S.small
  error n := by
    cases n with
    | zero =>
      rw [renewal, pow_zero, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (activity_pos _ _).le S.bound_pos)
    | succ n =>
      rw [renewal, mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos (activity_pos _ _)]
      refine (mul_le_mul_of_nonneg_left (S.error _) (activity_pos _ _).le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (pow_nonneg S.rate.le _)

end Kpz.ThermalState.Block
