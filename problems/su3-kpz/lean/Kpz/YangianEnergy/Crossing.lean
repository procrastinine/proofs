import Kpz.YangianEnergy.SegmentSpin

/-!
# Correlation of spin charges on opposite sides of a cut

Expanding the two intervals by a bounded number of sites adds
only terms in which the two spins are far apart. This gives an
exponentially accurate finite-ring approximation to the boundary
contribution to the variance.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


namespace Periodic

variable {d L m n : ℕ}

def crossing (q : One d) (a j b : ℕ) : Obs d L :=
  segmentSpin q a j * segmentSpin q j b

lemma crossing_grouped (q : One d) (a j b : ℕ) :
    Cells.cellMap d m L (crossing q (m*a) (m*j) (m*b)) =
      crossing (Cells.cellSpin q m) a j b := by
  rw [crossing, crossing, map_mul, Cells.segmentSpin_grouped, Cells.segmentSpin_grouped]

lemma crossing_norm [NeZero d] (q : One d) (a j b : ℕ) :
    ‖crossing (L := L) q a j b‖ ≤ (‖q‖*L)^2 := by
  rw [sq]
  exact (norm_mul_le ..).trans (mul_le_mul (segmentSpin_norm ..) (segmentSpin_norm ..)
    (norm_nonneg _) (by positivity))

lemma pad_crossing [NeZero d] (q : One d) {o a j b : ℕ} (ho : o+n ≤ L)
    (hj : j ≤ n) (hb : b ≤ n) :
    padL d 0 L o n (crossing q a j b) = crossing q (o+a) (o+j) (o+b) := by
  rw [crossing, crossing, padL_mul ho, pad_segmentSpin _ ho hj, pad_segmentSpin _ ho hb]

lemma crossing_split (q : One d) {a a' b b' j : ℕ}
    (h₁ : a' ≤ a) (h₂ : a ≤ j) (h₃ : j ≤ b) (h₄ : b ≤ b') :
    crossing (L := L) q a' j b' = crossing q a j b +
      segmentSpin q a' a * segmentSpin q j b' + segmentSpin q a j * segmentSpin q b b' := by
  unfold crossing
  rw [segmentSpin_split q h₁ h₂, segmentSpin_split q h₃ h₄]
  noncomm_ring

namespace UniformRing

variable [NeZero d] [NeZero L] {K : ℝ} {h : Two d}
    (U : UniformRing d K) (hh : hᴴ = h) (hk : ‖h‖ ≤ K)
    (q : One d) (hL : 4 ≤ L)

include hk in
lemma crossing_window {o : ℕ} (hl : 3*n+2 ≤ o) (hr : o+n*8+(3*n+2) ≤ L) :
    ‖gibbs (hamiltonian hL h) 1 (crossing q o (o+n*4) (o+n*8)) -
      bulkValue (openBond hh) 1 (crossing (L := n*8+1) q 0 (n*4) (n*8))‖ ≤
      2*U.C * U.ρ^n * (‖q‖*(n*8+1:ℕ))^2 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have he := U.interior hh hk hL hl (by omega : o+n*8+(3*n+1) ≤ l)
    (crossing q 0 (n*4) (n*8))
  rw [pad_crossing q (by omega) (by omega) (by omega)] at he
  have := U.pos
  have := U.rate
  exact he.trans (mul_le_mul_of_nonneg_left (crossing_norm ..) (by positivity))

include hh hk in
lemma crossing_extend {a a' b b' j : ℕ}
    (h₀ : ∀ x y, gibbs (hamiltonian hL h) 1 (segmentSpin q x y) = 0)
    (hc : n ≤ a') (hd : b' + n ≤ L) (h₁ : a' ≤ a) (h₂ : a + 2*n+1 ≤ j)
    (h₃ : j + 2*n+1 ≤ b) (h₄ : b ≤ b') :
    ‖gibbs (hamiltonian hL h) 1 (crossing q a' j b') -
      gibbs (hamiltonian hL h) 1 (crossing q a j b)‖ ≤
      8*U.C * U.ρ^n * (‖q‖*L)^2 := by
  have := U.pos
  have := U.rate
  have ht {u w z r : ℕ} (hu : n ≤ u) (hw : w + 2*n+1 ≤ z) (hz : z ≤ L) (hr : r+n ≤ L) :
      ‖gibbs (hamiltonian hL h) 1 (segmentSpin q u w * segmentSpin q z r)‖ ≤
        4*U.C * U.ρ^n * (‖q‖*L)^2 := by
    have he := U.separated hh hk hL ((segmentSpin_after q u w).weaken hu)
      (segmentSpin_before q u w) (segmentSpin_after q z r)
      ((segmentSpin_before q z r).weaken (by omega)) hw hz
    rw [connected, h₀, zero_mul, sub_zero] at he
    rw [sq, ← mul_assoc]
    exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left (segmentSpin_norm ..) (by positivity))
      (segmentSpin_norm ..) (norm_nonneg _) (by positivity))
  rw [crossing_split q h₁ (by omega : a ≤ j) (by omega : j ≤ b) h₄, gibbs_add,
    gibbs_add, add_assoc, add_sub_cancel_left]
  refine (norm_add_le ..).trans ((add_le_add (ht hc h₂ (by omega) hd)
    (ht (by omega) h₃ (by omega) (by omega))).trans_eq ?_)
  ring

end UniformRing
end Periodic
end Kpz.Yangian
