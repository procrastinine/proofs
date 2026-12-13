module

public import Mbl.Heisenberg.Current
public import Mbl.Heisenberg.Thermal.Trace

/-!
# Summing current errors at overlapping cuts

At infinite temperature disjoint centered observables are orthogonal.
A cubic moment of the radii suffices for all the other terms. In
particular there is no maximum over the chain length.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime Thermal
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {Λ : Finset ℤ} {x y : ℤ} {r s : ℝ} {A B : Op Λ}

lemma abs_trace_le (A : Op Λ) : |normalizedTrace A| ≤ ‖A‖ := by
  rw [← gibbs_zero_re (0 : Op Λ)]
  exact (Complex.abs_re_le_norm _).trans (gibbs_norm_le (IsSelfAdjoint.zero _) _ _)

/-- An observable with vanishing trace, controlled in norm and supported
to the right of x by at most r sites. -/
structure LocalTerm (x : ℤ) (r : ℝ) {Λ : Finset ℤ} (A : Op Λ) : Prop where
  hermitian : IsSelfAdjoint A
  mean : normalizedTrace A = 0
  small : ‖A‖ ≤ r
  support : ∃ y : ℤ, (y:ℝ) - x ≤ r ∧ Supported (Finset.Icc x y) A

private def near (x y : ℤ) (r : ℝ) : ℝ :=
  if |(x:ℝ)-y| ≤ r then r^2 else 0

private lemma near_nonneg (x y : ℤ) (r : ℝ) : 0 ≤ near x y r := by
  unfold near
  split <;> positivity

private lemma near_sum (Λ : Finset ℤ) (x : ℤ) (hr : 1 ≤ r) :
    ∑ y ∈ Λ, near x y r ≤ 3 * r^3 := by
  let m := ⌊r⌋₊
  have hm : (m:ℝ) ≤ r := Nat.floor_le (by linarith)
  have hs : (Λ.filter (fun y : ℤ => |(x:ℝ)-y| ≤ r)) ⊆ Finset.Icc (x-m) (x+m) := by
    intro y hy
    have he : ((x-y).natAbs : ℝ) ≤ r := by simpa using (mem_filter.mp hy).2
    have hh : (x-y).natAbs ≤ m := Nat.le_floor he
    rw [mem_Icc]
    omega
  have hc : (↑(Λ.filter fun y : ℤ => |(x:ℝ)-y| ≤ r).card : ℝ) ≤ 3*r := by
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith
  simp only [near, ← sum_filter, sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg r)).trans_eq (by ring)

private lemma term_product (ha : LocalTerm x r A) (hb : LocalTerm y s B) (hs : s ≤ r) :
    normalizedTrace (A * B) ≤ near x y r := by
  unfold near
  split
  · refine (le_abs_self _).trans ((abs_trace_le _).trans ((norm_mul_le A B).trans ?_))
    rw [sq]
    exact mul_le_mul ha.small (hb.small.trans hs) (norm_nonneg _) ((norm_nonneg A).trans ha.small)
  · rename_i h
    obtain ⟨i,hi,hai⟩ := ha.support
    obtain ⟨j,hj,hbj⟩ := hb.support
    have hd : Disjoint (Finset.Icc x i) (Finset.Icc y j) := by
      apply disjoint_left.mpr
      intro k hk hk'
      have hyi : (y:ℝ) ≤ i := by exact_mod_cast ((mem_Icc.mp hk').1.trans (mem_Icc.mp hk).2)
      have hxj : (x:ℝ) ≤ j := by exact_mod_cast ((mem_Icc.mp hk).1.trans (mem_Icc.mp hk').2)
      exact h (abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [hai.trace_mul hbj hd ha.hermitian.isHermitian,ha.mean,zero_mul]

private lemma term_pair (ha : LocalTerm x r A) (hb : LocalTerm y s B) :
    normalizedTrace (star A * B) ≤ near x y r + near y x s := by
  rw [ha.hermitian.star_eq]
  rcases le_total s r with h | h
  · exact (term_product ha hb h).trans (le_add_of_nonneg_right (near_nonneg _ _ _))
  · rw [show normalizedTrace (A*B) = normalizedTrace (B*A) by
      unfold normalizedTrace; rw [trace_mul_comm]]
    exact (term_product hb ha h).trans (le_add_of_nonneg_left (near_nonneg _ _ _))

/-- Bound a whole sum without assuming a common maximal radius.
Each overlapping pair is charged to the larger of its two radii. -/
theorem sum_local_terms {S : Finset ℤ} {F : ℤ → Op Λ} {R : ℤ → ℝ}
    (hR : ∀ x ∈ S, 1 ≤ R x) (hf : ∀ x ∈ S, LocalTerm x (R x) (F x)) :
    hsSq (∑ x ∈ S, F x) ≤ 6 * ∑ x ∈ S, R x ^ 3 := by
  have he : hsSq (∑ x ∈ S, F x) =
      ∑ x ∈ S, ∑ y ∈ S, normalizedTrace (star (F x) * F y) := by
    simp only [hsSq,star_sum,Finset.sum_mul,Finset.mul_sum,trace_sum,Complex.re_sum,
      Finset.sum_div,normalizedTrace]
    rw [sum_comm]
  rw [he]
  refine (sum_le_sum (fun x hx => sum_le_sum (fun y hy => term_pair (hf x hx) (hf y hy)))).trans ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y => near y x (R y))]
  have hb : (∑ x ∈ S, ∑ y ∈ S, near x y (R x)) ≤ 3 * ∑ x ∈ S, R x ^ 3 := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun x hx => near_sum S x (hR x hx)
  linarith

end Mbl.Heisenberg
