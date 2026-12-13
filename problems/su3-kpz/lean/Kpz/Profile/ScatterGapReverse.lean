import Kpz.Profile.ScatterGapCost

/-!
# Reversing the order of the two gates in the trace test
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Gap

open Casimir Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {W S X : Tensor ι d} {ρ L : ℝ}

def outer (W X : Tensor ι d) (p q r : Index d) :=
  adM (W q.1 p.2) (deriv W X (p.1,q.2) r)

def reordered (W S X : Tensor ι d) (ρ : ℝ) (p q r : Index d) :=
  ρ * pair (adM (block W p) (deriv S X q r)) (outer W X p q r)

def reflectedPair (W S X : Tensor ι d) (ρ : ℝ) (p q r : Index d) :=
  ρ * pair (term W S X p q r)
    (adM (W p.1 q.2) (deriv W X (q.1,p.2) r))

lemma Covariant.reordering_cost (hx : Covariant S X) (hw : ‖flatten W‖ ≤ 1) (hr : 0 ≤ ρ) :
    |∑ p, ∑ q, ∑ r, reordered W S X ρ p q r| ≤ 3*d*ρ*energy W X := by
  have hb := sum3_pair (fun p q r => adM (block W p) (deriv S X q r))
    (outer W X) 1 zero_le_one
  rw [hx.differentiated] at hb
  unfold reordered
  simp only [← mul_sum, abs_mul,abs_of_nonneg hr]
  rw [show 3*d*ρ*energy W X = ρ*(3*d*energy W X) by ring]
  apply mul_le_mul_of_nonneg_left _ hr
  unfold outer at hb ⊢
  linarith only [hb, outer_cost hw X]

lemma traceLeft_adjoint (W : Tensor ι d) (ρ : ℝ) :
    traceLeft Wᴴ ρ = -traceRight W ρ := by
  ext a f : 1
  simp only [traceLeft, traceRight,of_apply,conjTranspose_apply,star_eq_conjTranspose,
    conjTranspose_conjTranspose, Matrix.neg_apply, ← sum_neg_distrib, ← smul_neg]
  exact sum_congr rfl fun i _ => congrArg ((ρ:ℂ) • ·) (ad_antisymm _ _)

lemma pair_adjoint (A B : Matrix ι ι ℂ) : pair A B = pair Aᴴ Bᴴ := by
  rw [pair_symm, pair, pair, conjTranspose_conjTranspose, trace_mul_comm]

lemma Covariant.reflected (hx : Covariant S X) (W : Tensor ι d) (ρ : ℝ) (p q r : Index d) :
    reflectedPair W S X ρ p q r =
      reordered Wᴴ S X ρ p.swap q.swap r.swap - shiftedPair Wᴴ S X ρ p.swap q.swap r.swap := by
  have hD : (deriv W X (q.1,p.2) r)ᴴ = -deriv Wᴴ X (p.2,q.1) r.swap := by
    simp only [deriv,block, adjoint_ad, hx.entry_adjoint, conjTranspose_apply,star_eq_conjTranspose,
      Prod.fst_swap,Prod.snd_swap]
    exact ad_antisymm _ _
  have he : (adM (W p.1 q.2) (deriv W X (q.1,p.2) r))ᴴ = outer Wᴴ X p.swap q.swap r.swap := by
    rw [adjoint_ad,hD]
    simp only [outer,Prod.fst_swap, Prod.snd_swap,conjTranspose_apply,star_eq_conjTranspose,
      adM_apply'',Matrix.neg_mul,Matrix.mul_neg,neg_sub_neg]
  have ht : (term W S X p q r)ᴴ =
      adM (block Wᴴ p.swap) (deriv S X q.swap r.swap) - term Wᴴ S X p.swap q.swap r.swap := by
    rw [term,conjTranspose_mul,hx.deriv_adj,hx.skew,Matrix.neg_mul,term,adM_apply'']
    simp only [block,Prod.fst_swap, Prod.snd_swap,conjTranspose_apply,star_eq_conjTranspose]
    abel
  rw [reflectedPair,pair_adjoint,ht,he,pair_sub_left,mul_sub]
  rfl

lemma swap_three (F : Index d → Index d → Index d → ℝ) :
    (∑ p : Index d, ∑ q : Index d, ∑ r : Index d, F p.swap q.swap r.swap) =
      ∑ p, ∑ q, ∑ r, F p q r := by
  simp only [Fintype.sum_prod_type,Prod.swap_prod_mk]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

lemma Quadratic.reflected_bound (h : Quadratic W S ρ L) (hx : Covariant S X)
    (hs : ‖flatten S‖ ≤ L) :
    |∑ p, ∑ q, ∑ r, reflectedPair W S X ρ p q r| ≤
      d^2*mass X/8 + 68*d*L^2*Gap.energy W X := by
  have hw : ‖flatten Wᴴ‖ ≤ 1 := by
    rw [← flatten_adjoint, l2_opNorm_conjTranspose,h.op_norm]
  have ht : ‖flatten (traceLeft Wᴴ ρ)‖ ≤ 2*d*L := by
    rw [traceLeft_adjoint,map_neg,norm_neg]
    exact (h.trace_bounds hs).2
  simp only [hx.reflected,sum_sub_distrib,swap_three]
  refine (abs_sub _ _).trans ((add_le_add (hx.reordering_cost hw h.nonneg)
    (hx.exchange_bound hw h.size h.nonneg h.upper ht)).trans ?_)
  rw [hx.adjoint_energy]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.upper
    (Nat.cast_nonneg d : (0:ℝ) ≤ d)) (energy_nonneg W X)]

end Kpz.Profile.Scatter.Gap
