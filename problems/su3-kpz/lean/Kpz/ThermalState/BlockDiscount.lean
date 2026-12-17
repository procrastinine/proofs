import Kpz.ThermalState.BlockPotential

/-!
# Exponentially many opportunities for contraction

A factor strictly smaller than one paid at every disjoint singleton
run gives exponential decay in physical length. The estimate continues
to hold after conditioning on a renewal exactly at the far endpoint.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

namespace Law
variable (L : Law) {a s : ℝ} {k p : ℕ}

/-- Discounted renewal mass at a given length. -/
def discount (a : ℝ) (k p n : ℕ) :=
  ∑ js ∈ pieces n, L.product js * a^(hits k p js)

theorem discount_zero (a : ℝ) (k p : ℕ) : L.discount a k p 0 = 1 := by
  simp [discount, pieces, hits]

theorem discount_step (a : ℝ) (k p n : ℕ) :
    L.discount a k p (n+1) = ∑ j ∈ range (n+1),
      L.w j * a^(hit p j) * L.discount a k (remaining k p j) (n-j) := by
  rw [discount, sum_pieces]
  refine sum_congr rfl fun j _ => ?_
  rw [discount, Finset.mul_sum]
  refine sum_congr rfl fun js _ => ?_
  rw [hits, pow_add, product_cons]
  ring

theorem discount_bound (ha : 0 ≤ a) (ha' : a < 1) (hs : 1 < s)
    (ht : ∀ n, (∑ j ∈ range n, L.w j * s^(j+1)) ≤ 1 + L.loss a k)
    (n : ℕ) (hp : 1 ≤ p) (hk : p ≤ k) :
    L.discount a k p n * s^n ≤ 2 * (1 - L.loss a p) := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases n with
    | zero =>
      rw [L.discount_zero, pow_zero, mul_one]
      linarith [L.loss_bound ha ha' hp]
    | succ n =>
      rw [L.discount_step, Finset.sum_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (L.tilted_loss ha ha' hp hk hs ht n)
        (by norm_num : (0:ℝ) ≤ 2))
      rw [Finset.mul_sum]
      refine sum_le_sum fun j hj => ?_
      have h := mem_range.mp hj
      have hr := remaining_bounds hp hk j
      have hrec := ih (n-j) (by omega) hr.1 hr.2
      have he : s^(n+1) = s^(j+1) * s^(n-j) := by rw [← pow_add, show j+1+(n-j) = n+1 by omega]
      have hs0 := zero_le_one.trans hs.le
      have hb := mul_le_mul_of_nonneg_left hrec
        (mul_nonneg (mul_nonneg (L.wpos j).le (pow_nonneg hs0 (j+1))) (pow_nonneg ha (hit p j)))
      rw [he]
      linarith only [hb]

theorem conditioned_discount (ha : 0 ≤ a) (ha' : a < 1) (hk : 1 ≤ k) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ n,
      (∑ js ∈ pieces n, L.conditioned n js * a^(hits k k js)) ≤ K * Real.exp (-c * n) := by
  obtain ⟨s,hs,ht⟩ := L.tilt (L.loss_pos ha' k)
  obtain ⟨b,hb,hL⟩ := L.lower
  refine ⟨Real.log s, 2/b, Real.log_pos hs, by positivity, fun n => ?_⟩
  have hp := zero_lt_one.trans hs
  have he : Real.exp (-Real.log s * n) = (s^n)⁻¹ := by
    rw [neg_mul, mul_comm, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp]
  have H : L.discount a k k n * s^n ≤ 2 := by
    exact (L.discount_bound ha ha' hs ht n hk le_rfl).trans (by linarith [L.loss_pos ha' k])
  conv_lhs => simp only [conditioned, div_mul_eq_mul_div, ← Finset.sum_div]
  change L.discount a k k n / L.u n ≤ 2/b * Real.exp (-Real.log s*n)
  rw [he, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp n), div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right H (L.upos n).le).trans
    (div_le_div_of_nonneg_left (by norm_num) hb (hL n))

end Law
end Kpz.ThermalState.Block
