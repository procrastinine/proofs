module

public import Quench.FK.Grid
public import Quench.Potts.Torus.SquareAverage

/-!
# The ordinary square lattice under the paired row transfer

Even vertices hold the physical row colours. A single odd vertex at
the centre of each square is summed over in its four-corner weight.
The two coordinate steps of the ordinary square lattice follow the
two diagonals, alternating the parity of the vertices.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Matrix FK

abbrev Vertex (m n : ℕ) := Bool × Fin m × Fin n
abbrev Array (m n : ℕ) (C : Type*) := Fin m → Fin n → C

variable {m n : ℕ} {C : Type*}

def even (i : Fin m) (j : Fin n) : Vertex m n := (false,i,j)
def odd (i : Fin m) (j : Fin n) : Vertex m n := (true,i,j)

def fill (m n : ℕ) (C : Type*) :
    Array m n C × Array m n C ≃ (Vertex m n → C) where
  toFun p v := if v.1 then p.2 v.2.1 v.2.2 else p.1 v.2.1 v.2.2
  invFun s := (fun i j => s (even i j), fun i j => s (odd i j))
  left_inv _ := rfl
  right_inv _ := by funext v; rcases v with ⟨_|_,i,j⟩ <;> rfl

@[simp] theorem fill_even (x y : Array m n C) (i : Fin m) (j : Fin n) :
    fill m n C (x,y) (even i j) = x i j := rfl

@[simp] theorem fill_odd (x y : Array m n C) (i : Fin m) (j : Fin n) :
    fill m n C (x,y) (odd i j) = y i j := rfl

variable [NeZero m] [NeZero n]

def grid (m n : ℕ) [NeZero m] [NeZero n] : Grid (Vertex m n) where
  right v := if v.1 then even (v.2.1+1) (v.2.2+1) else odd v.2.1 v.2.2
  up v := if v.1 then even v.2.1 (v.2.2+1) else odd (v.2.1-1) v.2.2

variable [Fintype C] [DecidableEq C]

def corners (x y z w u : C) :=
  Grid.W x u * Grid.W u y * Grid.W z u * Grid.W u w

def starWeight (x y : Array m n C) :=
  ∏ i, ∏ j, corners (x i j) (x i (j+1)) (x (i+1) j) (x (i+1) (j+1)) (y i j)

theorem grid_weight [Nonempty C] (x y : Array m n C) :
    ((grid m n).model C).spinWeight univ (fill m n C (x,y)) = starWeight x y := by
  rw [Grid.full, Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [Fintype.prod_prod_type]
  change (∏ i, ∏ j, Grid.W (y i j) (x (i+1) (j+1)) * Grid.W (y i j) (x i (j+1))) *
    (∏ i, ∏ j, Grid.W (x i j) (y i j) * Grid.W (x i j) (y (i-1) j)) = _
  simp only [starWeight,corners,prod_mul_distrib]
  rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin m))
    (fun i => ∏ j, Grid.W (x i j) (y (i-1) j))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  ac_rfl

omit [NeZero m] [NeZero n] in
theorem short_real (a : ℝ) {r : ℝ} (h : r * Real.sqrt (q C) = 1) (x y : C) :
    Twist.short a (a*r) x y = a*r * Grid.W x y := by
  rw [Twist.short, Grid.W, δ]
  split
  · linear_combination -a*h
  ring

omit [NeZero m] [NeZero n] in
theorem long_real (a : ℝ) {r : ℝ} (h : q C * r = Real.sqrt (q C)) (x y : C) :
    Twist.long a (a*r) x y = a * Grid.W x y := by
  rw [Twist.long, Grid.W, δ, mul_left_comm (Fintype.card C : ℝ)]
  change a + a * (q C * r) * _ = _
  rw [h]
  ring

omit [NeZero m] [NeZero n] in
theorem cell_real (a : ℝ) {r : ℝ} (h : r * Real.sqrt (q C) = 1)
    (h' : q C * r = Real.sqrt (q C)) (x y z w : C) :
    Twist.cell a (a*r) x y z w = (a^2*r)^2 * ∑ u, corners x y z w u := by
  rw [Twist.cell, Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [long_real a h', short_real a h, short_real a h, long_real a h', corners,
    Grid.W_swap u x, Grid.W_swap w u]
  ring

theorem eliminate_odd (a : ℝ) {r : ℝ} (h : r * Real.sqrt (q C) = 1)
    (h' : q C * r = Real.sqrt (q C)) (x : Array m n C) :
    weight a r x = ((a^2*r)^2)^(m*n) * ∑ y, starWeight x y := by
  rw [weight_eq]
  simp only [Twist.weight, Twist.plain, Equiv.Perm.one_apply, finRotate_apply, cell_real a h h',
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [← pow_mul, Nat.mul_comm n m]
  simp only [starWeight, Fintype.prod_sum]

end Quench.Potts.SpinTorus
