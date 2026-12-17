import Kpz.YangianEnergy.CellInterval
import Kpz.ThermalCells.PeriodicCone

/-!
# Support through a change of cell size

The time evolution uses cells chosen once for its Hamiltonian.
After truncation the localized observable can be described in site
units again, and hence in any larger cells used for the Gibbs state.
-/

noncomputable section
open Fin.NatCast
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate


namespace Kpz.Yangian.Cells

open Periodic

variable {d p m n a b r L : ℕ} [NeZero d] [NeZero p] [NeZero L]

lemma OnInterval.of_cells {X : ChainOp d (p*L)}
    (ha : After a (cellMap d p L X)) (hb : Before b (cellMap d p L X)) :
    OnInterval p a b X := by
  refine OnInterval.iff.mpr ?_
  intro W hw
  have he : Commute (cellMap d p L W) (cellMap d p L X) := by
    apply disjoint_comm
    intro i
    by_cases h : i.val < a
    · exact Or.inr (ha i h)
    by_cases g : b ≤ i.val
    · exact Or.inr (hb i g)
    left
    apply cell_avoid
    intro j u v
    have hl := Nat.mul_le_mul_left p (show a ≤ i.val by omega)
    have hr := Nat.mul_le_mul_left p (show i.val+1 ≤ b by omega)
    rw [Nat.mul_succ] at hr
    have ht := hw (index p L (i,j)).val (by rw [index_val]; omega)
      (by rw [index_val]; omega) (eu u v)
    rw [Fin.cast_val_eq_self] at ht
    exact ht.eq
  exact (cellMap d p L).injective (by rw [map_mul,map_mul,he.eq])

omit [NeZero d] [NeZero p] in
lemma OnInterval.units {X : ChainOp d L} (h : OnInterval p a b X)
    {u w : ℕ} (ha : m*u ≤ p*a) (hb : p*b ≤ m*w) : OnInterval m u w X := by
  apply OnInterval.iff.mpr
  intro W hw
  exact OnInterval.iff.mp h W fun j hj hj' => hw j (ha.trans hj) (hj'.trans_le hb)

lemma supported_boundary {W : ChainOp d (p*(n+1))} {j : Fin (p*(n+1))}
    (i : Fin (n+1)) (hj : j.val + 1 = p * i.val)
    (hl : 3 ≤ i.val) (hu : i.val + 2 ≤ n+1)
    (hr : r ≤ p) (hw : Periodic.Around j r W) :
    SupportedAt i 2 (cellMap d p (n+1) W) := by
  have h₁ := Nat.mul_le_mul_left p hl
  have h₂ := Nat.mul_le_mul_left p hu
  rw [Nat.mul_add] at h₂
  have hp := NeZero.pos p
  intro k hk
  simp only [offset] at hk
  apply cell_avoid
  intro z
  apply hw.avoid
  apply separated (by omega) (by omega)
  rw [index_val]
  rcases (show k.val+3 ≤ i.val ∨ i.val+3 ≤ k.val by omega) with h|h
  · have he := Nat.mul_le_mul_left p h
    rw [Nat.mul_add] at he
    omega
  have he := Nat.mul_le_mul_left p h
  rw [Nat.mul_add] at he
  omega

end Kpz.Yangian.Cells
