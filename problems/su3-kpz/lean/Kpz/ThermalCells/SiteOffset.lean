import Kpz.ThermalCells.Offset
import Kpz.ThermalCells.Configuration
import Kpz.ThermalCells.RingPair

/-!
# From a displacement in sites to a displacement in cells

A fixed integer displacement can cross a cell boundary in either direction.
The signed representative on a sufficiently long ring agrees with the
integer quotient, including for the last slot in a cell.
-/

noncomputable section
open Finset Kpz.ThermalTransport
open scoped Fin.CommRing

namespace Kpz.Yangian

open Cells Periodic Equilibrium.Offset

variable {m L : ℕ} [NeZero m] [NeZero L]

namespace Periodic

lemma separation_cast (k : Fin L) : (separation L k : Fin L) = k := by
  change (((if 2*k.val < L then (k.val:ℤ) else (k.val:ℤ) - L) : ℤ) : Fin L) = k
  split_ifs
  · simp only [Int.cast_natCast, Fin.cast_val_eq_self]
  · simp only [Int.cast_sub, Int.cast_natCast, Fin.natCast_self, sub_zero, Fin.cast_val_eq_self]

lemma separation_int {x : ℤ} (hx : 2*x.natAbs < L) : separation L (x:Fin L) = x := by
  have : x ∈ univ.map (separation L) := by
    by_contra h
    exact hx.not_ge (outside h)
  obtain ⟨k, -, rfl⟩ := mem_map.mp this
  rw [separation_cast]

end Periodic

namespace Cells

lemma index_slot (i : Fin m) (x : ℤ) (hx : 2*(carry i x).natAbs < L) :
    index m L (0,i) + (x : Fin (m*L)) =
      index m L ((carry i x:Fin L),slot i x) := by
  let j := (carry i x : Fin L)
  have hj : separation L j = carry i x := separation_int hx
  have hz : (m:Fin (m*L)) * L = 0 := by rw [← Nat.cast_mul, Fin.natCast_self]
  have he : (m:Fin (m*L)) * (carry i x : Fin (m*L)) = m * (j.val:Fin (m*L)) := by
    rw [← hj]
    change (m:Fin (m*L)) *
      (((if 2*j.val < L then (j.val:ℤ) else (j.val:ℤ)-L) : ℤ) : Fin (m*L)) = _
    split_ifs
    · rw [Int.cast_natCast]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, mul_sub, hz, sub_zero]
  have hb := congrArg (fun y : ℤ => (y:Fin (m*L))) (balance i x)
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_mul, he] at hb
  rw [index_nat, index_nat, Fin.val_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_mul]
  exact hb.symm

end Cells
end Kpz.Yangian
