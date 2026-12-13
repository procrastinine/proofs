import Kpz.Profile.ScatterGapSpin

/-!
# A cyclic lower bound for the differentiated gate relation
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Gap

open Casimir Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {W S X : Tensor ι d} {ρ L : ℝ}

lemma rotate_sum {α : Type*} [Fintype α] (F : α → α → α → ℝ) :
    (∑ a, ∑ b, ∑ c, F b c a) = ∑ a, ∑ b, ∑ c, F a b c := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

/-- Three cyclically permuted terms have equal squared norms and equal
pairwise inner products after summation. Positivity of their squared
sum bounds a single cross term from below. -/
lemma cyclic_lower {α : Type*} [Fintype α] (A : α → α → α → Matrix ι ι ℂ) :
    (∑ p, ∑ q, ∑ r, hn (A p q r)^2) ≤
      2 * ∑ p, ∑ q, ∑ r, pair (A p q r) (A p q r+A q r p) := by
  let F (p q r : α) := hn (A p q r)^2 -
    2 * pair (A p q r) (A p q r + A q r p)
  have h (p q r : α) : F p q r + F q r p + F r p q ≤ 0 := by
    let X := A p q r
    let Y := A q r p
    let Z := A r p q
    have hp : 0 ≤ pair (X+Y+Z) (X+Y+Z) := by rw [pair_self]; exact sq_nonneg _
    simp only [pair_add, pair_add_left] at hp
    simp only [pair_self, pair_symm Y X, pair_symm Z Y,
      pair_symm X Z] at hp
    change hn X^2 - 2*pair X (X+Y) + (hn Y^2 - 2*pair Y (Y+Z)) +
      (hn Z^2 - 2*pair Z (Z+X)) ≤ 0
    simp only [pair_add,pair_self]
    linarith only [hp]
  have h₀ : (∑ p, ∑ q, ∑ r, (F p q r + F q r p + F r p q)) ≤ 0 :=
    sum_nonpos fun p _ => sum_nonpos fun q _ => sum_nonpos fun r _ => h p q r
  have h₁ := rotate_sum F
  have h₂ := rotate_sum (fun p q r => F q r p)
  simp only [sum_add_distrib] at h₀
  have h₃ : (∑ p, ∑ q, ∑ r, F p q r) ≤ 0 := by linarith only [h₀,h₁,h₂]
  simpa only [F,sum_sub_distrib,← mul_sum,sub_nonpos] using h₃

lemma Quadratic.cyclic_lower (h : Quadratic W S ρ L) (hx : Covariant S X) :
    d^2 * mass X ≤ ∑ p, ∑ q, ∑ r, pair (term W S X p q r) (cyclicPair W S X p q r) := by
  have he := Gap.cyclic_lower (term W S X)
  rw [h.term_mass hx] at he
  unfold cyclicPair
  linarith only [he]

end Kpz.Profile.Scatter.Gap
