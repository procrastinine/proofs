import Kpz.ThermalState.BlockLaw

/-!
# A positive renewal argument for exponential tails

An exponentially convergent renewal sequence forces a finite
exponential moment for the lengths. We first work with finite weighted
sums, where no convergence assumption on the length distribution is
needed. A bound on the weighted survival sum will imply normalization
as well.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

/-- Earlier weights transported by a geometric factor. -/
def convolution (f : ℕ → ℝ) (r : ℝ) (n : ℕ) := ∑ i ∈ range n, f i * r^(n-i)

theorem convolution_next (f : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    convolution f r (n+1) = r * convolution f r n + r * f n := by
  rw [convolution, sum_range_succ, convolution, Finset.mul_sum, show n+1-n = 1 by omega, pow_one,
    mul_comm (f n) r]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [show n+1-i = n-i+1 by omega, pow_succ]
  ring

theorem convolution_bound {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (n : ℕ) : (∑ j ∈ range n, convolution f r j) ≤
      (1-r)⁻¹ * ∑ j ∈ range n, f j := by
  have he := sum_range_sub (convolution f r) n
  have hz : convolution f r 0 = 0 := by simp [convolution]
  simp only [convolution_next, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, hz,
    sub_zero] at he
  have hc : 0 ≤ convolution f r n := sum_nonneg fun i _ => mul_nonneg (hf _) (pow_nonneg hr _)
  have hh : 0 ≤ ∑ i ∈ range n, f i := sum_nonneg fun i _ => hf i
  rw [le_inv_mul_iff₀ (sub_pos.mpr hr')]
  linarith [mul_le_of_le_one_left hh hr'.le]

namespace Law
variable (L : Law) {s : ℝ}

def weighted (s : ℝ) (i : ℕ) := L.w i * s^i

def lengths (s : ℝ) (n : ℕ) := ∑ i ∈ range n, L.weighted s i

def tails (s : ℝ) (n : ℕ) := ∑ i ∈ range n, L.survival i * s^i

theorem lengths_nonneg (hs : 0 ≤ s) (n : ℕ) : 0 ≤ L.lengths s n :=
  sum_nonneg fun i _ => mul_nonneg (L.wpos i).le (pow_nonneg hs _)

theorem tails_nonneg (hs : 0 ≤ s) (n : ℕ) : 0 ≤ L.tails s n :=
  sum_nonneg fun i _ => mul_nonneg (L.survival_nonneg i) (pow_nonneg hs _)

theorem lengths_next (s : ℝ) (n : ℕ) : L.lengths s (n+1) = L.lengths s n + L.w n * s^n :=
  sum_range_succ _ _

theorem tails_next (s : ℝ) (n : ℕ) : L.tails s (n+1) = L.tails s n + L.survival n * s^n :=
  sum_range_succ _ _

theorem survival_sum (s : ℝ) (n : ℕ) :
    L.survival n * s^n = 1 + (s-1) * L.tails s n - s * L.lengths s n := by
  induction n with
  | zero => simp [initial, tails, lengths]
  | succ n ih =>
    rw [L.decrease, sub_mul, pow_succ, ← mul_assoc, L.tails_next, L.lengths_next, ih]
    ring

theorem lengths_le (hs : 1 ≤ s) (n : ℕ) :
    L.lengths s n ≤ 1 + (s-1) * L.tails s n := by
  have hp := zero_le_one.trans hs
  have hh := mul_nonneg (L.survival_nonneg n) (pow_nonneg hp n)
  rw [L.survival_sum] at hh
  exact (le_mul_of_one_le_left (L.lengths_nonneg hp n) hs).trans (sub_nonneg.mp hh)

theorem weighted_remainder (hs : 0 ≤ s) (n : ℕ) :
    L.c * (L.survival n * s^n) ≤ L.weighted s n + L.K * (s * L.ρ)^n +
      L.K * convolution (L.weighted s) (s * L.ρ) n := by
  refine (mul_assoc L.c _ _).symm.trans_le
    ((mul_le_mul_of_nonneg_right (L.remainder_bound n) (pow_nonneg hs _)).trans_eq ?_)
  rw [add_mul, add_mul, mul_pow, mul_assoc L.K, mul_comm (L.ρ^n) (s^n), weighted,
    mul_assoc L.K _ (s^n), Finset.sum_mul, convolution]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [weighted, mul_pow, mul_assoc (L.w i) (s^i), ← mul_assoc (s^i), ← pow_add, Nat.add_sub_of_le h.le]
  ring

/-- Bound the finite weighted survival sum by the weighted length sum. -/
theorem tails_le (hs : 0 ≤ s) (hr : s * L.ρ < 1) (n : ℕ) :
    L.c * L.tails s n ≤
      L.lengths s n + L.K * (1-s*L.ρ)⁻¹ * (1+L.lengths s n) := by
  have hsr := mul_nonneg hs L.rate.le
  have h₁ := sum_le_sum (s := range n) fun j _ => L.weighted_remainder hs j
  simp only [sum_add_distrib, ← Finset.mul_sum] at h₁
  have h₂ : (∑ j ∈ range n, (s*L.ρ)^j) ≤ (1-s*L.ρ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hsr hr]
    exact (summable_geometric_of_lt_one hsr hr).sum_le_tsum _ (fun _ _ => pow_nonneg hsr _)
  have h₃ := convolution_bound (f := L.weighted s)
    (fun i => mul_nonneg (L.wpos i).le (pow_nonneg hs _)) hsr hr n
  exact h₁.trans ((add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ L.bound))
    (mul_le_mul_of_nonneg_left h₃ L.bound)).trans_eq (by unfold lengths; ring))

end Law
end Kpz.ThermalState.Block
