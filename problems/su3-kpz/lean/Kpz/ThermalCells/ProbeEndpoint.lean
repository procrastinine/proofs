import Kpz.ThermalCells.ProbeSwap

/-!
# The boundary operator on one cell

At order strictly below the cell length, the transformed insertion is
a matrix on the first register and the cell alone. The last scattering
of the probe can be frozen at regularity.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

namespace Probe

open Displacement
variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d L m n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V)

variable [NeZero L] [NeZero d]

variable {i : Fin L} {X : ℝ → PairM α (Fin d)}

omit [NeZero d] in
lemma smooth_moved (hX : Smooth X) (i : Fin L) (m : ℕ) : Smooth (moved Q i m X) :=
  let h := smooth_linear ((eB2 α).toLinearMap.restrictScalars ℝ) (walk_smooth Q i m)
  (h.mul (smooth_linear ((auxHom _ _).toLinearMap.restrictScalars ℝ) hX)).mul (smooth_star h)

omit [NeZero d] in
lemma smooth_stopped (hX : Smooth X) (i : Fin L) (m : ℕ) : Smooth (stopped Q i m X) :=
  (contDiff_const.mul (smooth_moved Q hX i m)).mul contDiff_const

omit [NeZero d] in
lemma continued (i : Fin L) (X : ℝ → PairM α (Fin d)) (m : ℕ) (z : ℝ) :
    moved Q i (m+1) X z =
      Ad (eB2 α (Q.placed (i+(m:Fin L)) z)) (moved Q i m X z) := by
  rw [moved,walk_last,map_mul,Ad_mul]
  rfl

lemma stopped_fixed (hm : m+1 < L) (X : ℝ → PairM α (Fin d)) (i : Fin L) (u z : ℝ) :
    Ad (eB2 α (Q.placed (i+((m+1:ℕ):Fin L)) u)) (stopped Q i m X z) =
      stopped Q i m X z := by
  apply Ad_fixed
  · rw [← eB2_conjTranspose,← map_mul,(Q.placed_unitary _ _).2,map_one]
  · exact stopped_comm Q (last_fresh i hm) (by omega) X z _

lemma same_stopped (i : Fin L) (hX : Smooth X) (hm : m < L) :
    Same m (moved Q i (m+1) X) (stopped Q i m X) := by
  induction m with
  | zero =>
    apply Same.zero
    rw [continued,Q.placed_zero]
    rfl
  | succ m ih =>
    let j := i + ((m+1 : ℕ) : Fin L)
    let P := fun t => eB2 α (Q.placed j t)
    have hp : Smooth P :=
      smooth_linear ((eB2 α).toLinearMap.restrictScalars ℝ) (Q.smooth_placed j)
    have hh := (ih (by omega)).freeze (smooth_moved Q hX _ _) (smooth_stopped Q hX _ _)
      hp (smooth_star hp)
      (fun t => (stopped_fixed Q hm X i t t).trans (stopped_fixed Q hm X i 0 t).symm)
    refine Same.trans (Same.of_eq fun t => continued Q i X (m+1) t) (hh.trans (Same.of_eq ?_))
    intro t
    unfold P
    rw [Q.placed_zero]
    rfl

variable [NeZero m]

def endpoint (m : ℕ) [NeZero m] (X : ℝ → PairM α (Fin d)) (z : ℝ) :=
  extract (stopped Q (0 : Fin m) (m-1) X z)

omit [NeZero d] in
lemma smooth_endpoint (hX : Smooth X) : Smooth (endpoint Q m X) :=
  smooth_linear extract (smooth_stopped Q hX _ _)

theorem same_endpoint (hX : Smooth X) :
    Same (m-1) (moved Q (0 : Fin m) m X)
      (fun z => eA2 (Fin d) (endpoint Q m X z)) := by
  have hm := NeZero.pos m
  have h := same_stopped Q (0 : Fin m) hX (show m-1 < m by omega)
  rw [Nat.sub_add_cancel hm] at h
  refine h.trans (Same.of_eq fun t => ?_)
  exact (recover (stopped_free Q (by omega : m-1 < m) X 0 t)).symm

end Probe
end Kpz.Yangian.Cells
