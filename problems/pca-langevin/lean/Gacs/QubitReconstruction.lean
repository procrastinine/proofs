import Gacs.QubitFrame

/-!
# Exact reconstruction from 72 products

Average first over the two signs and the two choices of inclination.
The remaining sums over axes recover each entry separately.
-/

open Finset
noncomputable section
namespace Gacs.Critical

def part (h : ℝ) (z : Table) (a : Pair) (i j : Axis) :=
  (∑ p : Bool, ∑ q : Bool, ∑ b : Bool,
    coord h z (i,j,p,q,b) * atom h (i,j,p,q,b) a) / 4

variable {h : ℝ} (hh : h ≠ 0) (z : Table)

include hh in
theorem part_mass (i j : Axis) :
    part h z (none,none) i j = 6 * corr z i i + 2 * normal z := by
  by_cases e : j = i <;> simp [part,coord,atom,bloch,sign,e,tilt] <;>
    field_simp <;> ring

theorem part_out (h : ℝ) (a i j : Axis) :
    part h z (some a,none) i j = if a = i then 6 * out z i else 0 := by
  by_cases e : j = i <;> by_cases b : a = i <;>
    simp [part,coord,atom,bloch,sign,first,b,e] <;> ring

include hh in
theorem part_in (a i j : Axis) :
    part h z (none,some a) i j = (if a = i then 6 * out z i else 0) +
      (if a = j ∧ j ≠ i then 9 * (inp z j - out z j) else 0) := by
  by_cases e : j = i
  · subst j
    by_cases b : a = i <;>
      simp [part,coord,atom,bloch,sign,second,first,b]
    ring
  by_cases b : a = i <;> by_cases c : a = j
  · exact (e (c.symm.trans b)).elim
  · simp [part,coord,atom,bloch,sign,second,first,e,b,Ne.symm e]
    ring
  · simp [part,coord,atom,bloch,sign,second,first,e,c]
    field_simp
    ring
  · simp [part,coord,atom,bloch,second,first,b,c]

include hh in
theorem part_corr (a b i j : Axis) :
    part h z (some a,some b) i j = if a = i then
      (if b = i then 6 * corr z i i else 0) +
      (if b = j ∧ j ≠ i then 18 * corr z i j else 0) else 0 := by
  by_cases d : a = i
  · subst a
    by_cases e : j = i
    · subst j
      by_cases k : b = i <;>
        simp [part,coord,atom,bloch,sign,second,first,k]
      ring
    by_cases m : b = i <;> by_cases n : b = j
    · exact (e (n.symm.trans m)).elim
    · simp [part,coord,atom,bloch,sign,second,first,e,m,Ne.symm e]
      ring
    · simp [part,coord,atom,bloch,sign,second,first,e,n]
      field_simp
      ring
    · simp [part,coord,atom,bloch,second,first,m,n]
  · simp [part,atom,bloch,first,d]

include hh in
theorem axes (a : Pair) :
    (∑ i, ∑ j, part h z a i j) = 18 * z a := by
  obtain ⟨_|i,_|j⟩ := a
  · simp only [part_mass hh,sum_add_distrib,sum_const,card_univ,
      show Fintype.card Axis = 3 by decide, nsmul_eq_mul, ← mul_sum]
    unfold normal mass
    ring
  · simp only [part_in hh,sum_add_distrib]
    have he (k : Axis) :
        (∑ l : Axis, if j = l ∧ l ≠ k then 9 * (inp z l - out z l) else 0) =
          if j = k then 0 else 9 * (inp z j - out z j) := by
      simp [ite_and, eq_comm]
    simp only [he]
    rw [sum_comm (f := fun k (_ : Axis) => if j = k then 6 * out z k else 0)]
    fin_cases j <;> simp [Axis,Fin.sum_univ_three,inp] <;> ring
  · rw [sum_comm]
    simp [part_out,Axis,out]
    ring
  · simp only [part_corr hh,← ite_sum_zero]
    simp [ite_and,Axis]
    split <;> simp_all [corr]
    ring

include hh in
theorem reconstruct (a : Pair) :
    (∑ l : Label, coord h z l * atom h l a / 72) = z a := by
  rw [← sum_div]
  have ht := axes hh z a
  unfold part at ht
  simp only [← sum_div] at ht
  simp only [Label,Fintype.sum_prod_type]
  linarith

end Gacs.Critical
