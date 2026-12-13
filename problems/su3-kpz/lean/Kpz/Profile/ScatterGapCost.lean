import Kpz.Profile.ScatterGapRotation

/-!
# Cost of the linear terms in the differentiated relation
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Gap

open Casimir Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {W S X : Tensor ι d} {ρ L : ℝ}

lemma sum_first {α : Type*} [Fintype α] (F : α → α → α → ℝ) (G : α → α → ℝ)
    (h : ∀ q r, (∑ p, F p q r) ≤ G q r) :
    (∑ p, ∑ q, ∑ r, F p q r) ≤ ∑ q, ∑ r, G q r := by
  rw [sum_comm]
  refine sum_le_sum fun q _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun r _ => h q r

lemma left_cost (W X : Tensor ι d) (hs : ‖flatten S‖ ≤ L) :
    (∑ p, ∑ q, ∑ r, hn (block S p * deriv W X q r)^2) ≤ d*L^2*energy W X := by
  simp only [energy,mul_sum]
  refine sum_first _ _ (fun q r => ?_)
  rw [Fintype.sum_prod_type]
  exact (Tensor.left_columns S _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) (Nat.cast_nonneg _))
    (sq_nonneg _))

lemma right_cost (W X : Tensor ι d) (hs : ‖flatten S‖ ≤ L) :
    (∑ p, ∑ q, ∑ r, hn (deriv W X p r * block S q)^2) ≤ d*L^2*energy W X := by
  simp only [energy,mul_sum]
  rw [sum_comm]
  refine sum_first _ _ (fun q r => ?_)
  rw [Fintype.sum_prod_type]
  exact (Tensor.right_columns S _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) (Nat.cast_nonneg _))
    (sq_nonneg _))

lemma sum3_sub {α : Type*} [Fintype α] (F G : α → α → α → Matrix ι ι ℂ) :
    (∑ p, ∑ q, ∑ r, hn (F p q r - G p q r)^2) ≤
      2*(∑ p, ∑ q, ∑ r, hn (F p q r)^2) + 2*(∑ p, ∑ q, ∑ r, hn (G p q r)^2) := by
  refine (sum_le_sum fun p _ => sum_le_sum fun q _ => sum_le_sum fun r _ =>
    sub_sq (F p q r) (G p q r)).trans_eq ?_
  simp only [sum_add_distrib, ← mul_sum]

lemma sum3_pair {α : Type*} [Fintype α] (F G : α → α → α → Matrix ι ι ℂ) (t : ℝ)
    (ht : 0 ≤ t) :
    2*t*|∑ p, ∑ q, ∑ r, pair (F p q r) (G p q r)| ≤
      (∑ p, ∑ q, ∑ r, hn (F p q r)^2) + t^2*(∑ p, ∑ q, ∑ r, hn (G p q r)^2) := by
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun q _ => abs_sum_le_sum_abs _ _))) (show 0 ≤ 2*t by positivity)).trans ?_
  simp only [mul_sum]
  refine (sum_le_sum fun p _ => sum_le_sum fun q _ => sum_le_sum fun r _ =>
    pair_young (F p q r) (G p q r) t ht).trans_eq ?_
  simp only [sum_add_distrib]

def linearTerm (W S X : Tensor ι d) (p q r : Index d) :=
  block S p * deriv W X q r - deriv W X p r * block S q - adM (block W q) (deriv S X p r)

lemma Quadratic.linear_bound (h : Quadratic W S ρ L) (hx : Covariant S X)
    (hs : ‖flatten S‖ ≤ L) :
    |∑ p, ∑ q, ∑ r, pair (term W S X p q r) (linearTerm W S X p q r)| ≤
      d^2*mass X/4 + 24*d*L^2*Gap.energy W X := by
  have hs₁ := left_cost W X hs
  have hs₂ := right_cost W X hs
  have hs₃ : (∑ p, ∑ q, ∑ r, hn (adM (block W q) (deriv S X p r))^2) ≤
      2*d*L^2*Gap.energy W X := by
    rw [sum_comm, hx.differentiated]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ h.size)) (energy_nonneg _ _)
  have hu := sum3_sub (fun p q r => block S p * deriv W X q r)
    (fun p q r => deriv W X p r * block S q)
  have hv := sum3_sub (fun p q r => block S p * deriv W X q r - deriv W X p r * block S q)
    (fun p q r => adM (block W q) (deriv S X p r))
  have he := sum3_pair (term W S X) (linearTerm W S X) 4 (by norm_num)
  rw [h.term_mass hx] at he
  unfold linearTerm at he ⊢
  linarith only [he,hs₁,hs₂,hs₃,hu,hv]

lemma crossed_permutation (F : Index d → Index d → Index d → ℝ) :
    (∑ p : Index d, ∑ q : Index d, ∑ r, F (q.1,p.2) (p.1,q.2) r) = ∑ p, ∑ q, ∑ r, F p q r := by
  simp only [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => arg 2; ext; rw [sum_comm]

lemma outer_cost (hw : ‖flatten W‖ ≤ 1) (X : Tensor ι d) :
    (∑ p : Index d, ∑ q : Index d, ∑ r, hn (adM (W q.1 p.2) (deriv W X (p.1,q.2) r))^2) ≤
      4*d*energy W X := by
  change (∑ p : Index d, ∑ q : Index d, ∑ r, hn (adM (block W (q.1,p.2)) (deriv W X (p.1,q.2) r))^2) ≤ _
  rw [crossed_permutation (fun p q r => hn (adM (block W p) (deriv W X q r))^2)]
  have h₁ := left_cost W X hw
  have h₂ := right_cost W X hw
  rw [sum_comm] at h₂
  simp only [adM_apply'']
  have h₃ := sum3_sub (fun p q r => block W p * deriv W X q r)
    (fun p q r => deriv W X q r * block W p)
  linarith only [h₁,h₂,h₃]

end Kpz.Profile.Scatter.Gap
