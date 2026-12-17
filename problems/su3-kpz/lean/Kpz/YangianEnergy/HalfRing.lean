import Kpz.YangianEnergy.PeriodicSpeed
import Kpz.YangianEnergy.ExchangeSpin

/-!
# The half-ring spin difference and the current at a cut

The first packet is positive on the first half and negative on the
other half. A shift by a quarter period produces a packet whose two
boundary currents are at equal distances from the cuts of the first.
-/

noncomputable section
open Fin.NatCast
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Yangian.Periodic

variable {d L : ℕ} [NeZero L] {H K A B D J Z : ChainOp d L}

variable {q : One d} {n a b r : ℕ}

lemma segment_ico (q : One d) (a : ℕ) (hb : b ≤ L) :
    segmentSpin (L := L) q a b = ∑ i ∈ Ico a b, loc (i:Fin L) q := by
  refine sum_bij' (fun i _ => i.val) (fun i _ => (i:Fin L)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_Ico.mpr (mem_filter.mp hi).2
  · intro i hi
    have h := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_univ _, by rwa [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]⟩
  · intro i _
    exact Fin.cast_val_eq_self _
  · intro i hi
    have h := mem_Ico.mp hi
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  · intro i _
    rw [Fin.cast_val_eq_self]

lemma segment_short [NeZero d] (q : One d) (a : ℕ) (hb : b ≤ L) :
    ‖segmentSpin (L := L) q a b‖ ≤ ((b-a:ℕ):ℝ) * ‖q‖ := by
  rw [segment_ico q a hb]
  refine (norm_sum_le _ _).trans ?_
  rw [← Nat.card_Ico a b,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => Kpz.Experiment.norm_loc_op_le _ q

lemma rotate_segment (q : One d) (a : ℕ) (hr : b + r ≤ L) :
    rotation d (r:Fin L) (segmentSpin q a b) = segmentSpin q (a+r) (b+r) := by
  rw [segment_ico q a (by omega : b ≤ L),map_sum,segment_ico q _ hr,
    ← Finset.sum_Ico_add' (fun j : ℕ => loc (j:Fin L) q)]
  exact sum_congr rfl fun i _ => by rw [Nat.cast_add]; exact rotate_loc _ _ _

def packet (q : One d) (a n : ℕ) : ChainOp d L :=
  segmentSpin q a (a+2*n) + segmentSpin q a (a+2*n) - charge q

omit [NeZero L] in
lemma packet_star (hq : qᴴ = q) (a n : ℕ) : (packet (L := L) q a n)ᴴ = packet q a n := by
  simp only [packet,segmentSpin,charge,conjTranspose_sub,conjTranspose_add,conjTranspose_sum,
    conjTranspose_loc,hq]

lemma packet_first (q : One d) (hL : 4*n = L) :
    rotation d (n:Fin L) (packet q 0 n) = packet q n n := by
  rw [packet,packet,map_sub,map_add,rotation_charge,
    rotate_segment q 0 (by omega : 0+2*n+n ≤ L),zero_add,zero_add,Nat.add_comm (2*n) n]

omit [NeZero L] in
lemma packet_half (q : One d) (hL : 4*n = L) :
    packet (L := L) q (2*n) n = -packet q 0 n := by
  have he : charge (L := L) q =
      segmentSpin q 0 (2*n) + segmentSpin q (2*n) L := by
    rw [← segment_full_charge,← segmentSpin_split q (by omega) (by omega)]
  rw [packet,packet,zero_add,show 2*n + 2*n = L by omega,he]
  abel

lemma packet_second (q : One d) (hL : 4*n = L) :
    rotation d (n:Fin L) (packet q n n) = -packet q 0 n := by
  rw [← packet_half q hL,packet,packet,map_sub,map_add,rotation_charge,
    rotate_segment q n (by omega : n+2*n+n ≤ L),show n+n = 2*n by omega,
    show n+2*n+n = 2*n+2*n by omega]

lemma packet_twice (q : One d) (hL : 4*n = L) :
    rotation d ((2*n:ℕ):Fin L) (packet q 0 n) = -packet q 0 n := by
  rw [← packet_half q hL,packet,packet,map_sub,map_add,rotation_charge,
    rotate_segment q 0 (by omega : 0+2*n+2*n ≤ L),zero_add]

end Kpz.Yangian.Periodic
