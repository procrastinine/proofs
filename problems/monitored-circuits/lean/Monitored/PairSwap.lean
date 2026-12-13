module

public import Monitored.PairLaw

/-!
# Local comparison of exchange and replacement
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

variable {X : Type*} [Fintype X]

def sectionAt (f : Pair × X → ℝ) (a : Pair) (x : X) := f (a,x)

def corr (K : Table X) (f : Pair × X → ℝ) (a b : Pair) :=
  bil K (sectionAt f a) (sectionAt f b)

theorem score_pair (M : Table Pair) (K : Table X) (f : Pair × X → ℝ) :
    score (M ⊗ₖ K) f = ∑ a, ∑ b, M a b * corr K f a b := bil_tensor M K f f

theorem corr_gap (K : Table X) (f : Pair × X → ℝ) (a b : Pair) :
    score K (sectionAt f a - sectionAt f b) =
      corr K f a a + corr K f b b - corr K f a b - corr K f b a :=
  score_sub K _ _

theorem swap_gap (p : ℝ) (K : Table X) (f : Pair × X → ℝ) :
    score (swap 0 ⊗ₖ K) f - score (swap p ⊗ₖ K) f =
      p / 4 * score K (sectionAt f (true,false) - sectionAt f (false,true)) := by
  simp only [score_pair,swap,of_apply, add_mul,ite_mul, zero_mul,sum_add_distrib,
    sum_ite_eq,mem_univ,ite_true,corr_gap]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Prod.swap_prod_mk]
  ring

theorem refresh_gap (p : ℝ) (K : Table X) (f : Pair × X → ℝ) :
    score (swap 0 ⊗ₖ K) f - score (refresh p ⊗ₖ K) f =
      p / 32 * ∑ a, ∑ b, score K (sectionAt f a - sectionAt f b) := by
  have ht : (∑ a, ∑ b, corr K f b a) = ∑ a, ∑ b, corr K f a b := sum_comm
  simp only [swap_zero,score_pair,refresh,of_apply, add_mul,ite_mul, zero_mul,
    sum_ite_eq,mem_univ,ite_true,corr_gap,sum_add_distrib,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum,ht]
  norm_num [Pair]
  ring

variable {U : Type*} [Fintype U] [DecidableEq U] {f : Pair × (U × X) → ℝ}

/-- At one pair the loss from swapping dominates the loss from
independent replacement at a smaller rate. Both parts of the
surrounding configuration can themselves be noisy. -/
theorem LocalTest.replace (h : LocalTest f) (hf : YesNo f)
    {Q : Table U} {K : Table X} {d c p : ℝ}
    (hq : Joint Q) (hk : Joint K) (hδ : Floor Q d) (hd : 0 ≤ d)
    (hc' : 2 * c * Fintype.card U ≤ d)
    (hp : 0 ≤ p) [Nonempty U] :
    score (swap p ⊗ₖ (Q ⊗ₖ K)) f ≤ score (refresh (c*p) ⊗ₖ (Q ⊗ₖ K)) f := by
  let T := Q ⊗ₖ K
  let L := score T (sectionAt f (true,false) - sectionAt f (false,true))
  have ht : T.PosSemidef := hq.psd.kronecker hk.psd
  have hu : (0:ℝ) < Fintype.card U := by positivity
  have he (a b : Pair) : 2*c * score T (sectionAt f a - sectionAt f b) ≤ L := by
    rw [← mul_le_mul_iff_left₀ hu,mul_right_comm, mul_comm L]
    exact (mul_le_mul_of_nonneg_right hc' (score_nonneg ht _)).trans
      (h.estimate hf hq hk hδ hd a b)
  have hs : 2*c * (∑ a, ∑ b, score T (sectionAt f a - sectionAt f b)) ≤ 16 * L := by
    have hm := sum_le_sum (s := univ) fun a _ =>
      sum_le_sum (s := univ) fun b _ => he a b
    simp only [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hm
    have hp' : (Fintype.card Pair : ℝ) = 4 := by simp [Pair]
    rw [hp'] at hm
    exact hm.trans_eq (by ring)
  apply (sub_le_sub_iff_left (score (swap 0 ⊗ₖ T) f)).mp
  rw [refresh_gap,swap_gap]
  change c*p/32 * (∑ a, ∑ b, score T (sectionAt f a - sectionAt f b)) ≤ p / 4 * L
  linarith only [mul_le_mul_of_nonneg_left hs hp]

end Monitored.Exclusion
