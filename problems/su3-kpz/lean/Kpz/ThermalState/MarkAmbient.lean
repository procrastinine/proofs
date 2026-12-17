import Kpz.ThermalState.MarkWord

/-!
# Conditional Gibbs intervals around the marked bond

The marked portion has a free Gibbs interval on each side. Their
lengths are exactly the margins left after subtracting the width of
the marked portion. The product formula applies also when a free
interval is empty.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

variable (η : Bond d) (β : ℝ) (S : Scale (Z η β))

/-- A free Gibbs interval, in the same convention as a fixed block. -/
def free (n : ℕ) : Segment d :=
  ⟨n, freeState η β n, freeState_nonnegative η β n, freeState_normalized η β n⟩

theorem free_eval (n : ℕ) (x : Word d) :
    ((law η β S).u n:ℂ) * (free η β n).eval x = total η β S x 0 n := by
  change ((law η β S).u n:ℂ) * ntr (freeState η β n * word x 0 n) = _
  rw [freeState_eval]; rfl

namespace Mark

/-- Full conditional state of an interval with l and r sites outside
the observed bond. -/
def ambient (l r : ℕ) (m : Mark) :=
  (free η β (l-left m)).join ((segment η β m).join (free η β (r-right m)))

theorem ambient_length {l r : ℕ} {m : Mark} (hl : left m ≤ l) (hr : right m ≤ r) :
    (ambient η β l r m).len = l+r+2 := by
  change l-left m + ((segment η β m).len + (r-right m)) = _
  rw [length, width]; omega

theorem ambient_eval (x : Word d) {l r : ℕ} (m : Mark) (hl : left m ≤ l) (hr : right m ≤ r) :
    (law η β S).bridge l r m * (ambient η β l r m).eval x =
      total η β S x 0 (l-left m) * (((law η β S).markRaw m:ℂ) *
        (segment η β m).eval (skip x (l-left m)) *
        total η β S (skip (skip x (l-left m)) (left m+right m+2)) 0 (r-right m)) := by
  rw [ambient, Segment.eval_join, Segment.eval_join, length, width,
    show (free η β (l-left m)).len = l-left m from rfl, Law.bridge, Law.outside,
    Law.outside, ite_eq_left hl, ite_eq_left hr, ← free_eval, ← free_eval]
  ring

theorem single_eval (x : Word d) (i j : ℕ) :
    ((law η β S).markRaw (.inl (i,j)):ℂ) * (segment η β (.inl (i,j))).eval x =
      part η β S x 0 (i+j+1) := rfl

theorem crossing_eval (x : Word d) (i j : ℕ) :
    ((law η β S).markRaw (.inr (i,j)):ℂ) * (segment η β (.inr (i,j))).eval x =
      part η β S x 0 i * part η β S (skip x (i+1)) 0 j := by
  rw [segment, Segment.eval_join, Law.markRaw, Complex.ofReal_mul, part, part,
    mul_mul_mul_comm]
  rfl

end Mark

theorem full_product (x : Word d) (l r : ℕ) :
    total η β S x 0 (l+r+2) =
      ∑' m, (law η β S).bridge l r m * (Mark.ambient η β l r m).eval x := by
  rw [sum_marks (l := l) (r := r), left_free]
  · refine sum_congr rfl fun i hi => ?_
    have hl := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [reached, Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hr := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [Mark.ambient_eval η β S x (.inl (i,j)) hl hr,
      Mark.ambient_eval η β S x (.inr (i,j)) hl hr, Mark.single_eval,
      Mark.crossing_eval, core, add_mul, mul_add]
    rfl
  · intro m hm
    rw [Law.bridge_invalid _ _ _ _ hm, zero_mul]

end Kpz.ThermalState.Block
