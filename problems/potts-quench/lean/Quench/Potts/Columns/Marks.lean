module

public import Quench.Potts.RowTwoRotation

/-!
# Two spin marks on a rectangular mesh

Transposing a mesh puts time cuts at two prescribed coordinates of a
single column. Each arc between the cuts may have its own spacing,
so the positions of the marks in physical time are exact for every
refinement.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] {m n N : ℕ}

theorem ringProduct_add {A : Type*} [Monoid A] (f : Fin (n+m) → A) :
    ringProduct f = ringProduct (fun i : Fin n => f (i.castAdd m)) *
      ringProduct (fun i : Fin m => f (i.natAdd n)) := by
  rw [ringProduct, List.ofFn_add, List.prod_append]
  rfl

theorem cut_product {A : Type*} [Monoid A] [NeZero m] (h : ℝ → A)
    (a b : ℝ) (G : A) :
    ringProduct (fun i : Fin (n+m) =>
      let M := h (Fin.append (fun _ : Fin n => a) (fun _ : Fin m => b) i)
      if Fin.natAdd n (0 : Fin m) = i then G * M else M) =
        h a ^ n * G * h b ^ m := by
  have he (i : Fin n) : Fin.natAdd n (0 : Fin m) ≠ i.castAdd m := by
    intro eq
    have hv := congrArg Fin.val eq
    simpa using i.isLt.ne hv.symm
  have hj (i : Fin m) : Fin.natAdd n (0 : Fin m) = i.natAdd n ↔ (0 : Fin m) = i := by
    constructor
    · exact fun h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    exact congrArg (Fin.natAdd n)
  rw [ringProduct_add]
  simp only [Fin.append_left, Fin.append_right, he, hj, ite_false, ringProduct_const,
    Twist.marked_product, Fin.val_zero, Nat.sub_zero, pow_zero, one_mul, mul_assoc]

variable [NeZero N] [NeZero n]

theorem twoMarks_paths (M : Matrix (Fin n → C) (Fin n → C) ℝ)
    (f g : C → ℝ) (i : Fin N) (j : Fin n) :
    twoMarks M f g i j =
      ∑ x : Fin N → Fin n → C,
      (∏ k, M (x k) (x (finRotate N k))) * f (x 0 0) * g (x i j) := by
  rw [twoMarks, ← Twist.closure_site, Twist.site, Twist.closure_two,
    show Twist.global (Fin n) (1 : Equiv.Perm C) = 1 by rfl, Twist.ring_one]
  rfl

theorem marked_paths (M : Fin n → Matrix (Fin N → C) (Fin N → C) ℝ)
    (f g : C → ℝ) (i : Fin n) (j : Fin N) :
    trace (Twist.site (n := N) 0 f * ringProduct
      (fun k => if i = k then Twist.site j g * M k else M k)) =
      ∑ x : Fin n → Fin N → C,
      (∏ k, M k (x k) (x (finRotate n k))) * f (x 0 0) * g (x i j) := by
  rw [← Twist.closure_site, Twist.closure_path]
  refine sum_congr rfl fun x _ => ?_
  have he (k : Fin n) : (Twist.ring n (Twist.global (Fin N) (1 : Equiv.Perm C))).advance x k =
      x (finRotate n k) := by
    rw [show Twist.global (Fin N) (1 : Equiv.Perm C) = 1 by rfl, Twist.ring_one]
    rfl
  have hg (k : Fin n) :
      (if i = k then Twist.site j g * M k else M k) (x k) (x (finRotate n k)) =
        (if i = k then g (x k j) else 1) * M k (x k) (x (finRotate n k)) := by
    split
    · rw [Twist.site, Matrix.diagonal_mul]
    rw [one_mul]
  simp only [he, hg, prod_mul_distrib, prod_ite_eq, mem_univ, ite_true]
  ac_rfl

theorem rectangle_turn_marked {d : Fin n → ℝ} (hd : ∀ k, 0 ≤ d k)
    (f g : C → ℝ) (i : Fin n) (j : Fin N) :
    trace (Twist.site (n := N) 0 f * ringProduct
      (fun k => if i = k then Twist.site j g * rectangle (finRotate N) (d k)
        else rectangle (finRotate N) (d k))) =
      twoMarks (column d) f g j i := by
  rw [marked_paths (fun k => rectangle (finRotate N) (d k)), twoMarks_paths]
  refine Fintype.sum_equiv (Twist.transposeArray (Fin n) (Fin N) C) _ _ fun x => ?_
  rw [column_cycle hd]
  dsimp only [rectangle, columnWeight, Twist.transposeArray]
  rw [prod_comm]
  simp only [prod_mul_distrib]
  rfl

omit [NeZero n] in
theorem rectangle_turn_two [NeZero m] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (f g : C → ℝ) (j : Fin N) :
    trace (Twist.site (n := N) 0 f * rectangle (finRotate N) a ^ n * Twist.site j g *
      rectangle (finRotate N) b ^ m) =
      twoMarks (column (Fin.append (fun _ : Fin n => a) (fun _ : Fin m => b))) f g j
        (Fin.natAdd n (0 : Fin m)) := by
  let : NeZero (n+m) := ⟨Nat.ne_of_gt (Nat.add_pos_right n (NeZero.pos m))⟩
  have hd (k : Fin (n+m)) : 0 ≤ Fin.append (fun _ : Fin n => a) (fun _ : Fin m => b) k := by
    induction k using Fin.addCases
    · rw [Fin.append_left]; exact ha
    rw [Fin.append_right]; exact hb
  rw [← rectangle_turn_marked hd, cut_product (fun d => rectangle (finRotate N) d)]
  simp only [mul_assoc]

end Quench.Potts
