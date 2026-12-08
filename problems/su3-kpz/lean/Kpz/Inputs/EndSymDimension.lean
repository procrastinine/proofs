import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

noncomputable section
open Finset TauCeti

namespace Kpz.Inputs

/-- The dominant weight `(j,0,…,0,-j)` for a space of dimension `n+2`. -/
def endWeight (n j : ℕ) : DominantWeight (n + 2) :=
  ⟨fun i => (if (i : ℕ) = 0 then (j : ℤ) else 0) -
    (if (i : ℕ) = n + 1 then (j : ℤ) else 0), by
    intro a b hab
    have hab' : a.val ≤ b.val := hab
    have ha := a.isLt
    have hb := b.isLt
    dsimp only
    split_ifs <;> omega⟩

private def edgeFactor (n j a b : ℕ) : ℚ :=
  if a < b then
    ((if a = 0 then (j : ℚ) else 0) + (if b = n + 1 then j else 0) +
      ((b : ℚ) - a)) / ((b : ℚ) - a)
  else 1

private theorem weylProduct (n j : ℕ) :
    (weylDimension (endWeight n j) : ℚ) =
      ∏ a : Fin (n + 2), ∏ b : Fin (n + 2), edgeFactor n j a b := by
  rw [weylDimension_eq_prod_prod_div]
  apply prod_congr rfl
  intro a _
  calc _ = ∏ b ∈ Ioi a, edgeFactor n j a b := by
          apply prod_congr rfl
          intro b hb
          have hFin : a < b := Finset.mem_Ioi.mp hb
          have hab : a.val < b.val := hFin
          have ha : a.val ≠ n+1 := by omega
          have hb' : b.val ≠ 0 := by omega
          simp only [endWeight, edgeFactor, hab, ha, hb', ite_false, ite_true]
          split_ifs <;> push_cast <;> ring
       _ = _ := Finset.prod_subset (Finset.subset_univ _) fun b _ hb => by
          have h : ¬ a.val < b.val := fun h => hb (Finset.mem_Ioi.mpr h)
          simp [edgeFactor, h]

private theorem splitProduct {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 2) → M) :
    ∏ i, f i = (f 0 * ∏ i : Fin n, f i.succ.castSucc) * f (Fin.last (n+1)) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  rfl

private def factor (j k : ℕ) : ℚ := ((j : ℚ) + k + 1) / ((k : ℚ) + 1)

private theorem factorProduct (n j : ℕ) :
    ∏ i : Fin n, factor j i = ((j + n).choose n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, factor]
    have h := Nat.add_one_mul_choose_eq (j + n) n
    have h' : ((j : ℚ) + n + 1) * ((j+n).choose n : ℚ) =
        ((j + n + 1).choose (n+1) : ℚ) * (n+1) := by exact_mod_cast h
    rw [← Nat.add_assoc]
    field_simp
    linarith

private theorem edge_middle (n j : ℕ) (a b : Fin n) :
    edgeFactor n j (a + 1 : ℕ) (b + 1 : ℕ) = 1 := by
  have hb : b.val + 1 ≠ n + 1 := by omega
  simp only [edgeFactor, Nat.succ_ne_zero, hb, ite_false, zero_add]
  split_ifs with h
  · simp only [Nat.cast_zero, zero_add]
    apply div_self
    exact sub_ne_zero.mpr (by exact_mod_cast Nat.ne_of_gt h)
  · rfl

private theorem edge_first (n j : ℕ) (b : Fin n) :
    edgeFactor n j 0 (b + 1 : ℕ) = factor j b := by
  simp [edgeFactor, factor, b.isLt.ne, add_assoc]

private theorem edge_last (n j : ℕ) (a : Fin n) :
    edgeFactor n j (a + 1 : ℕ) (n + 1) = factor j a.rev := by
  have ha : a.val + 1 < n + 1 := by omega
  have h : a.rev.val + 1 + a.val = n := by rw [Fin.val_rev]; omega
  have h' : (a.rev.val : ℚ) + 1 + a.val = n := by exact_mod_cast h
  simp [edgeFactor, factor, ha]
  congr 1 <;> linarith

private theorem edgeProduct (n j : ℕ) :
    ∏ a : Fin (n + 2), ∏ b : Fin (n + 2), edgeFactor n j a b =
      ((j+n).choose n : ℚ)^2 * ((2*j+n+1) / (n+1) : ℚ) := by
  have first : ∏ b : Fin (n+2), edgeFactor n j 0 b =
      ((j+n).choose n : ℚ) * ((2*j+n+1)/(n+1) : ℚ) := by
    rw [splitProduct]
    simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ, Fin.val_last, edge_first,
      factorProduct]
    simp [edgeFactor]
    left
    ring
  have mid (a : Fin n) : ∏ b : Fin (n+2), edgeFactor n j (a.val+1) b = factor j a.rev := by
    rw [splitProduct]
    simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ, Fin.val_last, edge_middle,
      Finset.prod_const_one, mul_one, edge_last]
    simp [edgeFactor]
  have last : ∏ b : Fin (n+2), edgeFactor n j (n+1) b = 1 := by
    apply Finset.prod_eq_one
    intro b _
    have h : ¬ n + 1 < b.val := by omega
    simp [edgeFactor, h]
  rw [splitProduct]
  simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ, Fin.val_last, first, mid, last, mul_one]
  have hr : (∏ a : Fin n, factor j a.rev) = ∏ a : Fin n, factor j a := by
    exact Equiv.prod_comp Fin.revPerm (fun a : Fin n => factor j a)
  rw [hr, factorProduct]
  ring

theorem endWeight_dimension (n j : ℕ) :
    weylDimension (endWeight n j) + ((j+n).choose (n+1))^2 =
      ((j+n+1).choose (n+1))^2 := by
  have h := (weylProduct n j).trans (edgeProduct n j)
  have ha := Nat.add_one_mul_choose_eq (j+n) n
  have hb := Nat.choose_succ_right_eq (j+n) n
  rw [Nat.add_sub_cancel] at hb
  have hA : ((j:ℚ)+n+1) * ((j+n).choose n : ℚ) =
      ((j+n+1).choose (n+1) : ℚ) * (n+1) := by exact_mod_cast ha
  have hB : ((j+n).choose (n+1) : ℚ) * (n+1) = ((j+n).choose n : ℚ) * j := by
    exact_mod_cast hb
  have den : (n:ℚ) + 1 ≠ 0 := by positivity
  have tgt : (weylDimension (endWeight n j) : ℚ) + ((j+n).choose (n+1) : ℚ)^2 =
      ((j+n+1).choose (n+1) : ℚ)^2 := by
    rw [h, (eq_div_iff den).2 hA.symm, (eq_div_iff den).2 hB]
    field_simp
    ring
  exact_mod_cast tgt

end Kpz.Inputs
