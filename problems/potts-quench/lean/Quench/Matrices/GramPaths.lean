module

public import Quench.Matrices.GramWindow
public import Quench.Potts.Twist.Marks

/-!
# The block trace as an ordinary square on a periodic path

Moving the origin of the path to the earlier endpoint leaves its
weight unchanged. The distance convention in the spectral formula
therefore gives exactly the second moment of a sample average.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat

open Matrix Potts

variable {X : Type*} [Fintype X] [DecidableEq X] {m j : ℕ}

def pathWeight (A : Matrix X X ℝ) (x : Fin m → X) := ∏ i, A (x i) (x (finRotate m i))

variable [NeZero m]

theorem spinWord_path (A : Matrix X X ℝ) (f g : X → ℝ) (i : Fin m) :
    spinWord A f g i.val (m-i.val) =
      ∑ x : Fin m → X, pathWeight A x * f (x 0) * g (x i) := by
  have he : diagonal f = Twist.closure 1 f := by
    ext a b
    by_cases h : a = b
    · subst a; simp [Twist.closure]
    simp [Twist.closure, h, Ne.symm h]
  rw [spinWord, he, Twist.closure_two, Twist.ring_one]
  rfl

omit [Fintype X] [DecidableEq X] in
theorem path_shift (A : Matrix X X ℝ) (x : Fin m → X) (a : Fin m) :
    pathWeight A (fun i => x (a+i)) = pathWeight A x := by
  rw [pathWeight, pathWeight, ← Equiv.prod_comp (Equiv.addLeft a)
    (fun i => A (x i) (x (finRotate m i)))]
  simp [finRotate_apply, add_assoc]

theorem spinWord_move (A : Matrix X X ℝ) (f g : X → ℝ) (a b : Fin m) :
    spinWord A f g (b-a).val (m-(b-a).val) =
      ∑ x : Fin m → X, pathWeight A x * f (x a) * g (x b) := by
  rw [spinWord_path, ← Equiv.sum_comp ((Equiv.addLeft a).symm.arrowCongr (Equiv.refl X))]
  refine sum_congr rfl fun x _ => ?_
  change pathWeight A (fun i => x (a+i)) * f (x (a+0)) * g (x (a+(b-a))) = _
  rw [path_shift, add_zero, add_sub_cancel]

theorem spinWord_ordered (A : Matrix X X ℝ) (f : X → ℝ)
    (hj : j ≤ m) {a b : Fin j} (hab : a ≤ b) :
    spinWord A f f (distance a b) (m-distance a b) =
      ∑ x : Fin m → X, pathWeight A x * f (x (Fin.ofNat m a.val)) * f (x (Fin.ofNat m b.val)) := by
  have ha : Fin.ofNat m a.val = ⟨a.val, a.isLt.trans_le hj⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (a.isLt.trans_le hj))
  have hb : Fin.ofNat m b.val = ⟨b.val, b.isLt.trans_le hj⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (b.isLt.trans_le hj))
  have he : ((Fin.ofNat m b.val : Fin m) - Fin.ofNat m a.val).val = distance a b := by
    rw [ha, hb, Fin.sub_val_of_le (by exact hab), distance, Nat.sub_eq_zero_of_le hab,
      zero_add]
  rw [← he, spinWord_move]

theorem spinWord_distance (A : Matrix X X ℝ) (f : X → ℝ)
    (hj : j ≤ m) (a b : Fin j) :
    spinWord A f f (distance a b) (m-distance a b) =
      ∑ x : Fin m → X, pathWeight A x * f (x (Fin.ofNat m a.val)) * f (x (Fin.ofNat m b.val)) := by
  rcases le_total a b with h|h
  · exact spinWord_ordered A f hj h
  rw [show distance a b = distance b a from Nat.add_comm _ _, spinWord_ordered A f hj h]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

def sample (j : ℕ) (f : X → ℝ) (x : Fin m → X) :=
  intervalMean j fun i => f (x (Fin.ofNat m i.val))

theorem block_path (A : Matrix X X ℝ) (f : X → ℝ) (hj : j ≤ m) :
    block A f j m = ∑ x : Fin m → X, pathWeight A x * sample j f x ^ 2 := by
  simp only [block, window, spinWord_distance A f hj, intervalMean_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [sample, mul_intervalMean, intervalMean_mul, sq, mul_assoc]

end Quench.Heat
