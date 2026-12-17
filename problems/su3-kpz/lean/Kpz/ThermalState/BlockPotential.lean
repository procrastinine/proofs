import Kpz.ThermalState.BlockTilt

/-!
# Detecting consecutive singleton blocks

Suppose p more singletons complete the next run of k. A completed
run earns a factor a between zero and one. The potential
1 − (1−a)(w₀/2)^p has a strictly positive drift margin at every
stage. We spend half the gain from the next singleton on a small
exponential tilt of the block lengths.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

/-- A singleton finishes a run exactly when one more was needed. -/
def hit (p j : ℕ) : ℕ := if j = 0 ∧ p = 1 then 1 else 0

/-- Reset after a success or after any nonsingleton. -/
def remaining (k p j : ℕ) := if j = 0 ∧ p ≠ 1 then p-1 else k

theorem remaining_bounds {k p : ℕ} (hp : 1 ≤ p) (hk : p ≤ k) (j : ℕ) :
    1 ≤ remaining k p j ∧ remaining k p j ≤ k := by
  unfold remaining; split <;> omega

/-- Greedily count disjoint runs of k singleton blocks, allowing an
initial partial run still needing p singletons. -/
def hits (k : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | p, j::js => hit p j + hits k (remaining k p j) js

namespace Law
variable (L : Law) {a s : ℝ} {k p : ℕ}

def loss (a : ℝ) (p : ℕ) := (1-a) * (L.w 0/2)^p

theorem loss_pos (ha : a < 1) (p : ℕ) : 0 < L.loss a p :=
  mul_pos (sub_pos.mpr ha) (pow_pos (half_pos (L.wpos 0)) _)

theorem loss_anti (ha : a < 1) (hk : p ≤ k) : L.loss a k ≤ L.loss a p :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (half_pos (L.wpos 0)).le
    (by linarith [L.singleton_le]) hk) (sub_nonneg.mpr ha.le)

theorem loss_bound (ha : 0 ≤ a) (ha' : a < 1) (hp : 1 ≤ p) : L.loss a p ≤ 1/2 := by
  refine (L.loss_anti ha' hp).trans ?_
  rw [loss, pow_one]
  exact (mul_le_of_le_one_left (half_pos (L.wpos _)).le (by linarith)).trans
    (by linarith [L.singleton_le])

theorem gain (ha : 0 ≤ a) (ha' : a < 1) (hp : 1 ≤ p) (k : ℕ) :
    2 * L.loss a p ≤ L.w 0 * (1 - a^(hit p 0) * (1 - L.loss a (remaining k p 0))) := by
  by_cases h : p = 1
  · subst p
    simp only [hit, remaining, and_self, ite_true, pow_one, ne_eq, not_true_eq_false,
      and_false, ite_false]
    calc
      _ = L.w 0 * (1 - a) := by rw [loss, pow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_of_le_one_right ha (sub_le_self _ (L.loss_pos ha' _).le)) _)
        (L.wpos 0).le
  · simp only [hit, remaining, h, and_false, ite_false, pow_zero, one_mul, ne_eq,
      not_false_eq_true, and_self, ite_true, sub_sub_cancel]
    rw [loss, loss, show p = p-1+1 by omega, pow_succ, Nat.add_sub_cancel]
    exact le_of_eq (by ring)

theorem tilted_gain (ha : 0 ≤ a) (ha' : a < 1) (hp : 1 ≤ p)
    (k : ℕ) (hs : 1 < s) :
    L.w 0 * s^(0+1) * (a^(hit p 0) * (1 - L.loss a (remaining k p 0))) ≤
      L.w 0 * s^(0+1) - 2 * L.loss a p := by
  have h := L.gain ha ha' hp k
  have hh := (mul_le_mul_of_nonneg_left h (zero_le_one.trans hs.le))
  have he := le_mul_of_one_le_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (L.loss_pos ha' p).le) hs.le
  rw [pow_one]
  linarith

theorem tilted_loss (ha : 0 ≤ a) (ha' : a < 1) (hp : 1 ≤ p)
    (hk : p ≤ k) (hs : 1 < s)
    (ht : ∀ n, (∑ j ∈ range n, L.w j * s^(j+1)) ≤ 1 + L.loss a k) (n : ℕ) :
    (∑ j ∈ range (n+1), L.w j * s^(j+1) *
      (a^(hit p j) * (1 - L.loss a (remaining k p j)))) ≤ 1 - L.loss a p := by
  have h := ht (n+1)
  rw [sum_range_succ'] at h ⊢
  have he := L.tilted_gain ha ha' hp k hs
  refine (add_le_add (sum_le_sum (g := fun i => L.w (i+1) * s^(i+1+1))
    (fun i _ => ?_)) he).trans ?_
  · exact mul_le_of_le_one_right
      (mul_nonneg (L.wpos _).le (pow_nonneg (zero_le_one.trans hs.le) _))
      ((mul_le_of_le_one_right (pow_nonneg ha _) (sub_le_self _ (L.loss_pos ha' _).le)).trans
        (pow_le_one₀ ha ha'.le))
  · linarith [L.loss_anti ha' hk]

end Law
end Kpz.ThermalState.Block
