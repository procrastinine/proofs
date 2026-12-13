module

public import Kpz.Profile.WaveTodaPolynomial
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Products in the interpolation formula for flag modes

The gaps in the eigenvalues split into differences and sums of
indices. Evaluating these products gives the factorial expression
for the weight seen by the first height.
-/

@[expose] public section

noncomputable section

open Finset

namespace Kpz.Profile.Toda

lemma product_factorial (n : ℕ) :
    (∏ j ∈ range n, ((j:ℝ)+1)) = n.factorial := by
  rw [← Finset.prod_range_add_one_eq_factorial,Nat.cast_prod]
  simp

lemma product_falling (n : ℕ) :
    (∏ j ∈ range n, ((n:ℝ)-j)) = n.factorial := by
  rw [← product_factorial,← Finset.prod_range_reflect (fun j => (j:ℝ)+1)]
  refine prod_congr rfl fun i hi => ?_
  have h : n-1-i+1+i = n := by rw [mem_range] at hi; omega
  symm
  rw [eq_sub_iff_add_eq]
  exact_mod_cast h

lemma product_rising (b n : ℕ) :
    (b.factorial:ℝ) * (∏ j ∈ range n, ((b:ℝ)+j+1)) = (b+n).factorial := by
  rw [← product_factorial,← product_factorial,prod_range_add]
  simp

lemma product_off_diag {n : ℕ} (i : Fin n) :
    (∏ j ∈ univ.erase i, |(i.val:ℝ)-j.val|) =
      i.val.factorial * ((n-1-i.val).factorial:ℝ) := by
  let f := fun j : ℕ => if i.val = j then (1:ℝ) else |(i.val:ℝ)-j|
  have h : (∏ j ∈ univ.erase i, |(i.val:ℝ)-j.val|) = ∏ j ∈ range n, f j := by
    rw [← Fin.prod_univ_eq_prod_range f,← Finset.prod_erase_mul _ _ (mem_univ i),
      show f i.val = 1 by simp [f],mul_one]
    refine prod_congr rfl fun j hj => ?_
    have he : i.val ≠ j.val := fun e => (mem_erase.mp hj).1 (Fin.ext e.symm)
    simp [f,he]
  rw [h,show (∏ j ∈ range n, f j) =
      ∏ j ∈ range (i.val + (n-1-i.val+1)), f j by
        rw [show i.val + (n-1-i.val+1) = n by omega],
    prod_range_add,prod_range_succ',Nat.add_zero,show f i.val = 1 by simp [f],mul_one,
    ← product_falling,← product_factorial]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have ht : (j:ℝ) < i.val := by exact_mod_cast hj
    simp [f,hj.ne',abs_of_pos (sub_pos.mpr ht)]
  · refine prod_congr rfl fun j _ => ?_
    unfold f
    rw [ite_eq_right (by omega),abs_sub_comm]
    push_cast
    rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]

lemma product_sum_diag {n : ℕ} (i : Fin n) :
    ((i.val+2).factorial:ℝ) * ((∏ j ∈ univ.erase i, ((i.val:ℝ)+j.val+3)) *
      (2*i.val+3)) = (i.val+2+n).factorial := by
  rw [show 2*(i.val:ℝ)+3 = (i.val:ℝ)+i.val+3 by ring,
    Finset.prod_erase_mul _ _ (mem_univ i),
    Fin.prod_univ_eq_prod_range (fun j => (i.val:ℝ)+j+3),← product_rising (i.val+2) n]
  refine congrArg (fun x : ℝ => ((i.val+2).factorial:ℝ) * x) ?_
  refine prod_congr rfl fun j _ => ?_
  push_cast
  ring

theorem eigenvalue_product {n : ℕ} (i : Fin n) :
    |∏ j ∈ univ.erase i, (eigen i.val-eigen j.val)| * (2*(i.val:ℝ)+3) *
      eigen i.val = ((n-1-i.val).factorial:ℝ) * (i.val+2+n).factorial := by
  have h (j : Fin n) : |eigen i.val-eigen j.val| =
      |(i.val:ℝ)-j.val| * ((i.val:ℝ)+j.val+3) := by
    rw [show eigen i.val-eigen j.val =
      ((i.val:ℝ)-j.val) * ((i.val:ℝ)+j.val+3) by unfold eigen; ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (i.val:ℝ)+j.val+3)]
  rw [abs_prod]
  simp_rw [h]
  rw [prod_mul_distrib,product_off_diag,← product_sum_diag i,
    Nat.factorial_succ (i.val+1),Nat.factorial_succ i.val,eigen]
  push_cast
  ring

theorem path_product {d : ℕ} (hd : 2 ≤ d) :
    (∏ j ∈ range (d-2), ((j:ℝ)+2)*(d-((j:ℝ)+2))) =
      ((d-1).factorial:ℝ) * (d-2).factorial := by
  have h₁ : (∏ j ∈ range (d-2), ((j:ℝ)+2)) = (d-1).factorial := by
    have h := product_rising 1 (d-2)
    rw [show 1+(d-2) = d-1 by omega,Nat.factorial_one,Nat.cast_one,one_mul] at h
    refine Eq.trans ?_ h
    refine prod_congr rfl fun j _ => ?_
    ring
  rw [prod_mul_distrib,h₁,← product_falling (d-2)]
  refine congrArg (fun x : ℝ => ((d-1).factorial:ℝ) * x) ?_
  refine prod_congr rfl fun j _ => ?_
  rw [Nat.cast_sub hd]
  push_cast
  ring

end Kpz.Profile.Toda
