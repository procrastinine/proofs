import Gacs.Passage

/-!
# An occupation bound from multiplicative drift

A weighted number of remaining errors may be exponentially large in the
linear size. If the total weight removed per unit time is at least half
this number, a logarithm gives a passage bound linear in size.
-/

open Real Finset

noncomputable section

namespace Gacs.Readout.Model

theorem log_drop {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b)/(1+a) ≤ Real.log (1+a) - Real.log (1+b) := by
  have hh := Real.log_le_sub_one_of_pos (show 0 < (1+b)/(1+a) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hh
  have he : (a-b)/(1+a) = 1 - (1+b)/(1+a) := by field_simp; ring
  linarith

theorem log_time {R : Type*} (A : Finset R) {a : ℝ} (ha : 1 ≤ a)
    (b : R → ℝ) (hb : ∀ j, 0 ≤ b j) (h : a ≤ 2 * ∑ j ∈ A, (a-b j)) :
    1 + ∑ j ∈ A, 4 * Real.log (1+b j) ≤ A.card * (4 * Real.log (1+a)) := by
  have he : (∑ j ∈ A, (a-b j))/(1+a) ≤ ∑ j ∈ A, (Real.log (1+a) - Real.log (1+b j)) := by
    rw [Finset.sum_div]
    exact sum_le_sum fun j _ => log_drop (by linarith) (hb j)
  have hf : (1:ℝ)/4 ≤ (∑ j ∈ A, (a-b j))/(1+a) :=
    (le_div_iff₀ (by linarith : 0 < 1+a)).mpr (by linarith)
  have hg := hf.trans he
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hg
  rw [← Finset.mul_sum]
  linarith

variable {X I R : Type*} [Fintype X] [Fintype I] [Fintype R]
  [DecidableEq X] [DecidableEq I]

theorem log_passage (m : Model X I R) {y : X} (hy : ∀ j, m.write j y = y)
    (P : X → Prop) (rank : X → ℕ) (W : X → ℝ)
    (hw : ∀ x, 0 ≤ W x) (hp : ∀ x, x ≠ y → 1 ≤ W x)
    (hd : ∀ x, P x → x ≠ y →
      W x ≤ 2 * ∑ j ∈ m.active x, (W x - W (m.write j x)))
    (hn : ∀ x, P x → x ≠ y → ∀ j ∈ m.active x,
      P (m.write j x) ∧ rank (m.write j x) < rank x)
    (x : X) (hx : P x) : m.Passage x y (4 * Real.log (1 + W x)) := by
  exact m.passage hy P rank (fun z => 4 * Real.log (1 + W z))
    (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [hw y])))
    (fun z hz he => log_time _ (hp z he) (fun j => W (m.write j z))
      (fun _ => hw _) (hd z hz he)) hn x hx

end Gacs.Readout.Model
