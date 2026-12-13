module

public import Quench.Matrices.LocalPaths
public import Quench.Potts.Torus.SquareAverage
public import Quench.Potts.Torus.SquareVacuum

/-!
# Local observables of the diagonal square array

An observable has square support and is invariant under reversal
of either coordinate. It may ignore any subset of its inputs.
The same convention applies to a constant or a centred observable.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Matrix Heat
variable {C : Type*} {j n m t a b : ℕ} {r c d l : ℝ} {P : Bulk l}

abbrev ArrayAt (C : Type*) (n m : ℕ) := Fin m → Fin n → C

structure BoxMark (C : Type*) (j : ℕ) where
  read : ArrayAt C j j → ℝ
  revTime : ∀ z, read (fun i => z i.rev) = read z
  revSpace : ∀ z, read (fun i a => z i a.rev) = read z

namespace BoxMark

variable (Y : BoxMark C j)

def turn : BoxMark C j where
  read z := Y.read (fun i a => z a i)
  revTime z := Y.revSpace (fun i a => z a i)
  revSpace z := Y.revTime (fun i a => z a i)

theorem turn_turn : Y.turn.turn = Y := rfl

def center (c : ℝ) : BoxMark C j where
  read z := Y.read z - c
  revTime z := by rw [Y.revTime]
  revSpace z := by rw [Y.revSpace]

theorem center_turn (c : ℝ) : (Y.center c).turn = Y.turn.center c := rfl

def constant (C : Type*) (j : ℕ) (c : ℝ) : BoxMark C j where
  read _ := c
  revTime _ := rfl
  revSpace _ := rfl

def neutral (g : Equiv.Perm C) : Prop :=
  ∀ z, Y.read (fun i a => g (z i a)) = Y.read z

theorem neutral.turn {Y : BoxMark C j} {g : Equiv.Perm C} (h : Y.neutral g) :
    Y.turn.neutral g := fun z => h (fun i a => z a i)

theorem neutral.center {Y : BoxMark C j} {g : Equiv.Perm C} (h : Y.neutral g) (c : ℝ) :
    (Y.center c).neutral g := fun z => congrArg (· - c) (h z)

variable [NeZero n]

def view (p : Fin n) (z : Fin j → Fin n → C) :=
  Y.read fun i a => z i (p+Fin.ofNat n a.val)

theorem view_rev (p : Fin n) (z : Fin j → Fin n → C) :
    Y.view p (fun i => z i.rev) = Y.view p z :=
  Y.revTime (fun i a => z i (p+Fin.ofNat n a.val))

variable [NeZero m]

def atSite (i : Fin m) (p : Fin n) (x : ArrayAt C n m) :=
  Y.read fun k a => x (i+Fin.ofNat m k.val) (p+Fin.ofNat n a.val)

theorem atSite_center (c : ℝ) (i : Fin m) (p : Fin n) (x : ArrayAt C n m) :
    (Y.center c).atSite i p x = Y.atSite i p x - c := rfl

theorem atSite_turn (i : Fin m) (p : Fin n) (x : ArrayAt C n m) :
    Y.atSite i p x = Y.turn.atSite p i (Twist.transposeArray (Fin m) (Fin n) C x) := rfl

theorem atSite_segment (i : Fin m) (p : Fin n) (x : ArrayAt C n m) :
    Y.atSite i p x = Y.view p (Local.segment j i.val x) := by
  have he (k : ℕ) : Fin.ofNat m (i.val+k) = i+Fin.ofNat m k := by
    ext
    change (i.val+k)%m = (i.val + k%m)%m
    exact (Nat.add_mod i.val k m).trans (by rw [Nat.mod_eq_of_lt i.isLt])
  simp only [atSite,view,Local.segment,he]

theorem atSite_translate (i k : Fin m) (p q : Fin n) (x : ArrayAt C n m) :
    Y.atSite k q (translate i p x) = Y.atSite (i+k) (p+q) x := by
  simp only [atSite,translate_apply,add_assoc]

variable [Fintype C] [DecidableEq C]

def first (P : Bulk l) (n m : ℕ) [NeZero n] [NeZero m] :=
  ∑ x : ArrayAt C n m, weight (scale P) (bond l) x * Y.atSite 0 0 x

def pair (P : Bulk l) (i : Fin m) (p : Fin n) :=
  ∑ x : ArrayAt C n m, weight (scale P) (bond l) x * Y.atSite 0 0 x * Y.atSite i p x

theorem first_turn (P : Bulk l) :
    Y.first P n m = Y.turn.first P m n := by
  refine Fintype.sum_equiv (Twist.transposeArray (Fin m) (Fin n) C) _ _ fun x => ?_
  rw [weight_swap,Y.atSite_turn]

theorem pair_turn (P : Bulk l) (i : Fin m) (p : Fin n) :
    Y.pair P i p = Y.turn.pair P p i := by
  refine Fintype.sum_equiv (Twist.transposeArray (Fin m) (Fin n) C) _ _ fun x => ?_
  rw [weight_swap,Y.atSite_turn,Y.atSite_turn i]

theorem first_site (P : Bulk l) (i : Fin m) (p : Fin n) :
    ∑ x : ArrayAt C n m, weight (scale P) (bond l) x * Y.atSite i p x = Y.first P n m := by
  rw [first]
  conv_rhs => rw [← Equiv.sum_comp (translate i p)]
  simp only [weight_translate,Y.atSite_translate,add_zero]

theorem pair_shift (P : Bulk l) (i k : Fin m) (p q : Fin n) :
    ∑ x : ArrayAt C n m, weight (scale P) (bond l) x * Y.atSite i p x * Y.atSite k q x =
      Y.pair P (k-i) (q-p) := by
  rw [pair]
  conv_rhs => rw [← Equiv.sum_comp (translate i p)]
  simp only [weight_translate,Y.atSite_translate,add_zero,add_sub_cancel]

theorem pair_reverse (P : Bulk l) (i : Fin m) (p : Fin n) :
    Y.pair P (-i) (-p) = Y.pair P i p := by
  rw [← zero_sub i,← zero_sub p,← Y.pair_shift,pair]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem pair_square (P : Bulk l) (i : Fin m) (p : Fin n) :
    ∑ x : ArrayAt C n m, weight (scale P) (bond l) x * Y.atSite i p x ^ 2 =
      Y.pair P (0:Fin m) (0:Fin n) := by
  simpa only [sq,← mul_assoc,sub_self] using Y.pair_shift P i i p p

def matrix (P : Bulk l) (p : Fin n) :=
  Local.insert (transfer C n (scale P) (bond l)) (Y.view p)

omit [NeZero m] in
theorem symmetric [Nonempty C] (D : Calibrated C P) (p : Fin n) : (Y.matrix P p)ᵀ = Y.matrix P p :=
  Local.insert_symmetric (gram n _ (bond_dual D)).symmetric (Y.view_rev p)

omit [NeZero m] in
theorem center_matrix (P : Bulk l) (c : ℝ) (p : Fin n) :
    (Y.center c).matrix P p = Y.matrix P p - c • transfer C n (scale P) (bond l) ^ (j+1) := by
  unfold matrix
  rw [← Local.insert_const,← Local.insert_sub]
  rfl

theorem pair_trace (P : Bulk l) (i : Fin m) (p : Fin n)
    (hi : j < i.val) (hm : j+i.val < m) :
    Y.pair P i p =
      trace (Y.matrix P 0 * transfer C n (scale P) (bond l) ^ (i.val-(j+1)) *
        (Y.matrix P p * transfer C n (scale P) (bond l) ^ (m-i.val-(j+1)))) := by
  rw [matrix,matrix,Local.insert_trace _ _ _ hi hm]
  simp only [pair,Y.atSite_segment,Fin.val_zero,weight]

end BoxMark

end Quench.Potts.SpinTorus
