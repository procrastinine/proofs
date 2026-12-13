import Kpz.Profile.ScatterGapWeak

/-!
# One contraction of the commutator identity
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Gap

open Casimir Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {W S X : Tensor ι d} {ρ L : ℝ}

lemma sum_cross {α : Type*} [Fintype α] (F : α → α → α → α → α → α → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ i, ∑ e, ∑ f, F a b c i e f) = ∑ e, ∑ i, ∑ a, ∑ f, ∑ c, ∑ b, F a b c i e f := by
  conv_lhs => arg 2; ext a; arg 2; ext b; arg 2; ext c; rw [sum_comm]
  conv_lhs => arg 2; ext a; arg 2; ext b; rw [sum_comm]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext a; arg 2; ext b; rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext a; rw [sum_comm]
  conv_lhs => arg 2; ext e; rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext i; arg 2; ext a; arg 2; ext b; rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext i; arg 2; ext a; rw [sum_comm]
  conv_lhs => arg 2; ext e; arg 2; ext i; arg 2; ext a; arg 2; ext f; rw [sum_comm]

lemma sum_cross_four {α : Type*} [Fintype α] (F : α → α → α → α → ℝ) :
    (∑ a, ∑ b, ∑ e, ∑ f, F a b e f) = ∑ e, ∑ a, ∑ b, ∑ f, F a b e f := by
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]

def shiftedPair (W S X : Tensor ι d) (ρ : ℝ) (p q r : Index d) :=
  ρ * pair (term W S X p q r)
    (adM (W q.1 p.2) (deriv W X (p.1,q.2) r))

lemma shiftedPair_trace (W S X : Tensor ι d) (ρ : ℝ) :
    (∑ p, ∑ q, ∑ r, shiftedPair W S X ρ p q r) =
      ∑ e, ∑ i, ∑ a, ∑ f, pair (tested W S X ρ a i e f) (deriv W X (a,i) (e,f)) := by
  simp only [shiftedPair, Fintype.sum_prod_type, ad_transfer _ (W _ _) _, ← pair_smul_left]
  rw [sum_cross]
  simp only [tested, pair_sum_left]

lemma pair_young (A B : Matrix ι ι ℂ) (t : ℝ) (ht : 0 ≤ t) :
    2*t*|pair A B| ≤ hn A^2+t^2*hn B^2 := by
  refine (mul_le_mul_of_nonneg_left (abs_pair _ _) (by positivity : 0 ≤ 2*t)).trans ?_
  nlinarith only [sq_nonneg (hn A - t*hn B)]

lemma crossed_energy (W X : Tensor ι d) :
    (∑ e, ∑ i, ∑ a, ∑ f, hn (deriv W X (a,i) (e,f))^2) = energy W X := by
  rw [energy]
  simp only [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm,sum_cross_four]

lemma Covariant.exchange_bound (hx : Covariant S X) (hw : ‖flatten W‖ ≤ 1)
    (hl : 1 ≤ L) (hρ : 0 ≤ ρ) (hu : ρ ≤ L^2) (ht : ‖flatten (traceLeft W ρ)‖ ≤ 2*d*L) :
    |∑ p, ∑ q, ∑ r, shiftedPair W S X ρ p q r| ≤
      d^2*mass X/8 + 65*d*L^2*energy W X := by
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos _)
  have hl' := zero_lt_one.trans_le hl
  let t := 128*(d:ℝ)*L^2
  have hp : 0 < t := by unfold t; positivity
  rw [shiftedPair_trace]
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun e _ => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _)))) (show 0 ≤ 2*t by positivity)).trans ?_
  simp only [mul_sum]
  refine (sum_le_sum fun e _ => sum_le_sum fun i _ => sum_le_sum fun a _ =>
    sum_le_sum fun f _ => pair_young (tested W S X ρ a i e f) (deriv W X (a,i) (e,f))
      t hp.le).trans ?_
  simp only [sum_add_distrib, ← mul_sum, crossed_energy]
  refine (add_le_add (hx.tested_mass hw ht) le_rfl).trans ?_
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hρ hu 2) (show 0 ≤ (d:ℝ)^2 by positivity)) (energy_nonneg W X)
  have he := mul_nonneg (show 0 ≤ (d:ℝ)^2 * (L^2)^2 by positivity) (energy_nonneg W X)
  unfold t
  linarith only [hb,he]

end Kpz.Profile.Scatter.Gap
