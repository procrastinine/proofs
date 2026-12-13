import Kpz.Profile.ScatterGapExchange

/-!
# The mass of the spin derivative and its three-site test
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Gap

open Casimir Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {W S X : Tensor ι d} {ρ L : ℝ}

lemma site_difference (Y : Tensor ι d) (hy : ∑ i, Y i i = 0) :
    (∑ a, ∑ b, ∑ c, ∑ f, hn ((if a=f then Y c b else 0) -
      (if c=b then Y a f else 0))^2) = 2*d*mass Y := by
  have hp (a b c f : Fin d) :
      hn ((if a=f then Y c b else 0) - (if c=b then Y a f else 0))^2 =
      (if a=f then hn (Y c b)^2 else 0) + (if c=b then hn (Y a f)^2 else 0) -
      (if a=f then (if c=b then 2 * pair (Y b b) (Y a a) else 0) else 0) := by
    by_cases h : a=f <;> by_cases g : c=b
    · subst c; subst f
      rw [pair_symm]
      simp only [ite_true, hn_sub_sq, pair]
      ring
    all_goals simp [h,g,hn_neg,show hn (0:Matrix ι ι ℂ)=0 by simp [hn]]
  have hp' (a : Fin d) : (∑ b, pair (Y b b) (Y a a)) = 0 := by
    rw [← pair_sum_left,hy]
    simp [pair]
  simp only [hp, sum_sub_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq',
    mem_univ, ite_true, sum_ite_irrel, sum_const_zero, ← mul_sum, hp', sub_zero, mul_zero,
    sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sum_comm (f:=fun b c => hn (Y c b)^2)]
  unfold mass
  ring

lemma Covariant.spin_energy (hx : Covariant S X) : energy S X = 2*d*mass X := by
  simp only [energy, Fintype.sum_prod_type, hx.deriv_eq]
  exact site_difference X hx.zero

lemma Quadratic.term_mass (h : Quadratic W S ρ L) (hx : Covariant S X) :
    (∑ p, ∑ q, ∑ r, hn (term W S X p q r)^2) = 2*d^2*mass X := by
  have he (Y : Matrix ι ι ℂ) :
      (∑ p, hn (block W p * Y)^2) = d * hn Y^2 := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [block,column_energy _ W h.unit, sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
  rw [sum_comm]
  simp only [term]
  have hm : (∑ q, ∑ p, ∑ r, hn (block W p * deriv S X q r)^2) = d * Gap.energy S X := by
    simp only [Gap.energy,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    simp only [he]
  rw [hm,hx.spin_energy]
  ring

lemma Covariant.differentiated (hx : Covariant S X) (W : Tensor ι d) :
    (∑ p, ∑ q, ∑ r, hn (adM (block W p) (deriv S X q r))^2) = 2*d*energy W X := by
  have he (p : Index d) :
      (∑ q, ∑ r, hn (adM (block W p) (deriv S X q r))^2) =
        2*d*∑ q, hn (deriv W X p q)^2 := by
    let Y : Tensor ι d := Matrix.of fun i j => adM (block W p) (X i j)
    have hz : (∑ i, Y i i) = 0 := by
      simp only [Y, of_apply, adM_apply'', sum_sub_distrib, ← Matrix.mul_sum,
        ← Matrix.sum_mul, hx.zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
    rw [← show mass Y = ∑ q, hn (deriv W X p q)^2 by
      simp only [mass,Y,of_apply,Fintype.sum_prod_type,deriv,block]]
    rw [← site_difference Y hz]
    simp only [Fintype.sum_prod_type, hx.deriv_eq, Y, of_apply, map_sub]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun f _ => ?_
    split_ifs <;> simp [adM_apply'']
  simp only [he,← mul_sum,energy]

end Kpz.Profile.Scatter.Gap
