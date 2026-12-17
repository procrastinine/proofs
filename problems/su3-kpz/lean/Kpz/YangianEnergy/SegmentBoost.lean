import Kpz.YangianEnergy.MomentVariation

/-!
# A boost on two adjacent intervals

At the shared cut the coefficient of the boost vanishes. On either
interval the whole derivative is therefore supported at its far
endpoint. After grouping it occupies only the two cells meeting
at that endpoint.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


namespace Periodic

variable {d L : ℕ} [NeZero L] {q : One d} {h : Two d}
    (hL : 4 ≤ L) (hc : Commute h (total q))

include hc in
theorem saw_segment (i k j : Fin L) (hik : i.val ≤ k.val) :
    spinDeriv (saw hL h j) (segmentSpin q (i.val+1) (k.val+1)) =
      ramp j i • outgoing hL h q i - ramp j k • outgoing hL h q k := by
  have hA := segmentSpin_split q (L := L) (Nat.zero_le (i.val+1))
    (b := i.val+1) (c := k.val+1) (by omega)
  rw [segmentSpin_arc, segmentSpin_arc] at hA
  rw [← sub_eq_iff_eq_add'.mpr hA, spinDeriv, ← ad_apply, map_sub, smul_sub,
    saw, arc_continuity (fun t => (link_charge hL hc t).smul_left _),
    arc_continuity (fun t => (link_charge hL hc t).smul_left _),
    weighted_cut hL hc, weighted_cut hL hc, weighted_cut hL hc]
  abel

include hc in
theorem saw_left {a j : ℕ} (ha : 1 ≤ a) (hj : j ≤ L) (haj : a ≤ j)
    (p : Fin L) (hp : p.val+1 = j) :
    Around (⟨a-1, by omega⟩ : Fin L) 2 (spinDeriv (saw hL h p) (segmentSpin q a j)) := by
  let i : Fin L := ⟨a-1,by omega⟩
  have hi : i.val+1 = a := by dsimp [i]; omega
  have he := saw_segment hL hc i p p (by omega)
  rw [hi, hp, show ramp p p = 0 by simp [ramp], zero_smul, sub_zero, ← cut_bond hL hc] at he
  rw [he]
  exact (cut_around (local_link hL h) (link_charge hL hc) i).smul _

include hc in
theorem saw_right {j b : ℕ} (hb : b ≤ L) (hjb : j ≤ b)
    (p : Fin L) (hp : p.val+1 = j) :
    Around (⟨b-1, by omega⟩ : Fin L) 2 (spinDeriv (saw hL h p) (segmentSpin q j b)) := by
  let i : Fin L := ⟨b-1,by omega⟩
  have hi : i.val+1 = b := by dsimp [i]; omega
  have he := saw_segment hL hc p i p (by omega)
  rw [hp, hi, show ramp p p = 0 by simp [ramp], zero_smul, zero_sub, ← neg_smul,
    ← cut_bond hL hc] at he
  rw [he]
  exact (cut_around (local_link hL h) (link_charge hL hc) i).smul _

omit [NeZero L] in
lemma crossing_deriv (B : Obs d L) (q : One d) (a j b : ℕ) :
    spinDeriv B (crossing q a j b) =
      spinDeriv B (segmentSpin q a j) * segmentSpin q j b +
        segmentSpin q a j * spinDeriv B (segmentSpin q j b) := by
  simp only [spinDeriv, crossing, smul_mul_assoc, mul_smul_comm, ← smul_add]
  congr 1
  noncomm_ring

lemma saw_segment_norm [NeZero d] (h : Two d) (i : Fin L) (q : One d) (a j : ℕ) :
    ‖spinDeriv (saw hL h i) (segmentSpin q a j)‖ ≤
      4 * ‖h‖ * ‖q‖ * (L:ℝ)^3 := by
  refine (spinDeriv_norm ..).trans ?_
  calc
    _ ≤ 2 * (2 * ‖h‖ * L^2) * (‖q‖*L) := by
      gcongr
      · exact saw_norm ..
      · exact segmentSpin_norm ..
    _ = _ := by ring

end Periodic

namespace Cells

variable {d L r m a : ℕ} [NeZero L] [NeZero m] [NeZero d]

theorem boundary_support {X : Obs d (m*L)} {i : Fin (m*L)} (hr : r < m) (ha : 2 ≤ a)
    (hb : a+1 ≤ L) (hi : i.val+1 = m*a) (hx : Periodic.Around i r X) :
    After (a-1) (cellMap d m L X) ∧ Before (a+1) (cellMap d m L X) := by
  have hl := Nat.mul_le_mul_left m ha
  have hh := Nat.mul_le_mul_left m hb
  rw [Nat.mul_succ] at hh
  constructor
  · intro p hp
    apply cell_avoid
    intro b
    apply hx.avoid
    apply separated (by omega) (by omega)
    left
    rw [index_val]
    have he := Nat.mul_le_mul_left m (by omega : p.val+1+1 ≤ a)
    rw [Nat.mul_succ, Nat.mul_succ] at he
    omega
  · intro p hp
    apply cell_avoid
    intro b
    apply hx.avoid
    apply separated (by omega) (by omega)
    right
    rw [index_val]
    have he := Nat.mul_le_mul_left m hp
    rw [Nat.mul_succ] at he
    omega

end Cells
end Kpz.Yangian
