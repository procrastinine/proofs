import Kpz.ThermalCells.Displacement
import Kpz.ThermalCells.Grouped

/-!
# A derivative propagated through the next cell

Unitarity turns a logarithmic derivative into a sum of transported
one-site derivatives. This calculation takes place before tracing the
probe. It works for adjacent intervals of unequal lengths.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

namespace Displacement

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma velocity_product {M W : ℝ → Mat ι} (hM : Smooth M) (hW : Smooth W)
    (hw : ∀ z, W z * (W z)ᴴ = 1) (z : ℝ) :
    velocity (fun u => M u * W u) z = velocity M z + Ad (M z) (velocity W z) := by
  have he := ((smooth_diff hM z).mul (smooth_diff hW z)).deriv
  change deriv (fun u => M u * W u) z = _ at he
  rw [velocity,he,conjTranspose_mul,Matrix.add_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc (deriv M z), hw, Matrix.mul_one]
  simp only [velocity,Ad,Matrix.mul_assoc]

end Displacement

open Displacement

variable {N d L m n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V)

variable [NeZero L]

def walk (i : Fin L) (m : ℕ) (z : ℝ) :=
  monodromy (fun _ => Q.R z) (segment i m)

lemma walk_zero (i : Fin L) : walk Q i 0 = fun _ => 1 := by
  funext z
  simp [walk,segment_zero,monodromy]

lemma walk_last (i : Fin L) (m : ℕ) :
    walk Q i (m+1) = fun z => Q.placed (i+(m : Fin L)) z * walk Q i m z := by
  funext z
  rw [walk,segment_end,monodromy_cons]
  rfl

lemma walk_first (i : Fin L) (m : ℕ) (z : ℝ) :
    walk Q i (m+1) z = walk Q (i+1) m z * Q.placed i z := by
  rw [walk,segment_start,monodromy_append,monodromy_cons]
  simp [walk,monodromy,RationalSquare.placed]

lemma walk_smooth (i : Fin L) (m : ℕ) : Smooth (walk Q i m) :=
  smooth_monodromy (W := fun t _ => Q.R t) _ (fun _ => Q.smooth_R)

lemma walk_unit [NeZero d] (i : Fin L) (m : ℕ) (z : ℝ) :
    walk Q i m z * (walk Q i m z)ᴴ = 1 := by
  induction m with
  | zero => rw [walk_zero,conjTranspose_one,mul_one]
  | succ m ih =>
    rw [walk_last,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (walk Q i m z),
      ih,Matrix.mul_one,(Q.placed_unitary _ _).2]

lemma velocity_placed (i : Fin L) (z : ℝ) :
    velocity (Q.placed i) z = Q.moved i 0 z := by
  have he := iterated_linear ((thA (α := Fin d) (d := d) i).toLinearMap.restrictScalars ℝ)
    Q.smooth_R 1 z
  rw [iteratedDeriv_one,iteratedDeriv_one] at he
  rw [velocity,show deriv (Q.placed i) z = thA i (deriv Q.R z) from he,Q.placed_star,
    Q.moved_zero,map_mul]

lemma single_motion (i : Fin L) (n : ℕ) (z : ℝ) :
    Ad (walk Q (i+1) n z) (Q.moved i 0 z) = Q.moved i n z := by
  induction n with
  | zero => rw [walk_zero,Ad,conjTranspose_one,one_mul,mul_one]
  | succ n ih =>
    rw [walk_last,Ad_mul,ih,Q.moved_succ,Ad,Nat.cast_add,Nat.cast_one,
      add_assoc,add_comm (1 : Fin L)]

theorem walk_motion [NeZero d] (i : Fin L) (m n : ℕ) (z : ℝ) :
    Ad (walk Q (i+(m:Fin L)) n z) (velocity (walk Q i m) z) =
      ∑ j : Fin m, Q.moved (i+(j.val:Fin L)) (m-1-j.val+n) z := by
  induction m generalizing n with
  | zero =>
    have hz : deriv (fun _ : ℝ => (1 : register d L)) z = 0 :=
      (hasDerivAt_const z (1 : register d L)).deriv
    simp [walk_zero,Ad,velocity,hz]
  | succ m ih =>
    rw [walk_last, velocity_product (Q.smooth_placed _) (walk_smooth Q i m)
      (walk_unit Q i m),Ad_add,velocity_placed,Nat.cast_add,Nat.cast_one,
      ← add_assoc, single_motion,← Ad_mul,← walk_first, ih, Fin.sum_univ_castSucc]
    rw [add_comm,Fin.val_last,Nat.add_sub_cancel,Nat.sub_self,zero_add]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Fin.val_castSucc,show m-1-j.val+(n+1) = m-j.val+n by omega]

end Kpz.Yangian.Cells
