import Gacs.ErasedKernel

/-!
# Simultaneous erasures on overlapping neighbourhoods

For each displacement the wiring of the sites is a permutation.
Coins can be grouped either at the source or the destination of
each incidence. The product weight is the same in both orders.
-/

noncomputable section

namespace Gacs.Erasure.Incidence

open Finset

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def coin (r : ℝ) (b : Bool) := if b then r else 1 - r

def row (r : ℝ) (v : D → Bool) := ∏ d, coin r (v d)

def law (r : ℝ) (c : I → D → Bool) := ∏ i, row r (c i)

def keep (c : I → D → Bool) : Finset I :=
  univ.filter fun i => c i ≠ fun _ => true

omit [DecidableEq I] [DecidableEq D] in
theorem law_nonneg {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1) (c : I → D → Bool) :
    0 ≤ law r c := by
  refine prod_nonneg fun i _ => prod_nonneg fun d _ => ?_
  unfold coin
  split <;> linarith

theorem row_total (r : ℝ) : ∑ v : D → Bool, row r v = 1 := by
  unfold row
  rw [← Fintype.prod_sum (fun (_ : D) b => coin r b)]
  simp [coin]

theorem law_total (r : ℝ) : ∑ c : I → D → Bool, law r c = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun (_ : I) v => row r (D := D) v)]
  simp [row_total]

omit [DecidableEq D] in
theorem row_const (r : ℝ) (b : Bool) :
    row r (fun _ : D => b) = (coin r b) ^ Fintype.card D := by
  simp [row]

theorem row_other (r : ℝ) (v : D → Bool) :
    ∑ w, (if w ≠ v then row r w else 0) = 1 - row r v := by
  apply eq_sub_iff_add_eq.mpr
  have h : ∑ w, (if w = v then row r w else 0) = row r v := Fintype.sum_ite_eq' v _
  conv_lhs => rhs; rw [← h]
  rw [← sum_add_distrib,← row_total (D := D) r]
  apply sum_congr rfl
  intro w _
  by_cases hw : w = v <;> simp [hw]

omit [Fintype I] in
theorem row_test (r : ℝ) (S : Finset I) (i : I) :
    ∑ w : D → Bool, (if (w ≠ fun _ => true) ↔ i ∈ S then row r w else 0) =
      if i ∈ S then 1 - r^Fintype.card D else r^Fintype.card D := by
  by_cases h : i ∈ S
  · simpa [h,row_const,coin] using row_other r (fun _ : D => true)
  · simp [h,row_const,coin]

theorem retained (r : ℝ) : Retention (law r (I := I) (D := D)) keep (r^Fintype.card D) := by
  intro S
  rw [sum_filter]
  calc
    _ = ∑ c : I → D → Bool, ∏ i, (if (c i ≠ fun _ => true) ↔ i ∈ S then
        row r (c i) else 0) := by
      apply sum_congr rfl
      intro c _
      have hk : keep c = S ↔ ∀ i, (c i ≠ fun _ => true) ↔ i ∈ S := by
        simp [Finset.ext_iff,keep]
      by_cases h : keep c = S
      · rw [ite_eq_left h,prod_ite_of_true (fun i _ => (hk.mp h) i)]
        rfl
      · obtain ⟨i,hi⟩ := not_forall.mp (mt hk.mpr h)
        rw [ite_eq_right h]
        exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
    _ = ∏ i, (if i ∈ S then 1 - r^Fintype.card D else r^Fintype.card D) := by
      rw [← Fintype.prod_sum (fun i (v : D → Bool) =>
        if (v ≠ fun _ => true) ↔ i ∈ S then row r v else 0)]
      exact prod_congr rfl fun i _ => row_test r S i
    _ = _ := by
      have hm : univ.filter (fun i => i ∈ S) = S := by ext; simp
      have hn : univ.filter (fun i => i ∉ S) = Sᶜ := by ext; simp
      rw [prod_ite,hm,hn,prod_const,prod_const,card_compl]
      rfl

/-- Group coins by their readers. Each displacement gives a matching. -/
def gather (σ : D → Equiv.Perm I) : Equiv.Perm (I → D → Bool) where
  toFun c i d := c (σ d i) d
  invFun c i d := c ((σ d).symm i) d
  left_inv c := by ext; simp
  right_inv c := by ext; simp

omit [DecidableEq I] [DecidableEq D] in
theorem preserved (σ : D → Equiv.Perm I) (r : ℝ) (c : I → D → Bool) :
    law r (gather σ c) = law r c := by
  unfold law row
  rw [prod_comm,prod_comm (s := (univ : Finset I)) (t := (univ : Finset D))
    (f := fun i d => coin r (c i d))]
  exact prod_congr rfl fun d _ => Equiv.prod_comp (σ d) fun i => coin r (c i d)

end Gacs.Erasure.Incidence
