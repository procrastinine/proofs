import Kpz.YangianEnergy.SpinCut
import Kpz.ThermalHierarchy.Boost

/-!
# Finite real combinations of commuting charges

Use the coefficient space of the thermodynamic hierarchy, indexed
from zero. The coordinate shift is the successor map of the boost
recurrence. Every fixed finite combination fits on all sufficiently
long rings together with its successor.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

open Kpz.ThermalHierarchy

namespace Periodic

def width (c : Flows) : ℕ := c.support.sup (fun n => n+2)

lemma width_le {c : Flows} {L : ℕ} : width c ≤ L ↔ ∀ n ∈ c.support, n+2 ≤ L :=
  Finset.sup_le_iff

lemma width_shift (c : Flows) : width (shift c) ≤ width c + 1 := by
  apply width_le.mpr
  intro n hn
  rw [Finsupp.mem_support_iff] at hn
  cases n with
  | zero => exact (hn (shift_zero c)).elim
  | succ n =>
    rw [shift_succ] at hn
    exact Nat.succ_le_succ (width_le.mp le_rfl n (Finsupp.mem_support_iff.mpr hn))

lemma Local.widen {d L m n : ℕ} [NeZero L] {i : Fin L} {M : ChainOp d L}
    (h : Local i m M) (hm : m ≤ n) : Local i n M :=
  fun X hx => h X fun j hj => hx j (segment_mono i hm hj)

end Periodic

namespace RationalSquare

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)

variable [NeZero L]

def flow (L : ℕ) [NeZero L] : Flows →ₗ[ℝ] ChainOp d L :=
  Finsupp.linearCombination ℝ (Q.chargeAt L)

def flowDensity (i : Fin L) : Flows →ₗ[ℝ] ChainOp d L :=
  Finsupp.linearCombination ℝ (fun n => Q.densityAt n i)

def flowMotion (i : Fin L) : Flows →ₗ[ℝ] ChainOp d L :=
  Finsupp.linearCombination ℝ (fun n => Q.motion n i)

lemma flow_axis (n : ℕ) : Q.flow L (axis n) = Q.chargeAt L n := by
  simp [flow, axis]

lemma flow_sum (c : Flows) : Q.flow L c = ∑ n ∈ c.support, c n • Q.chargeAt L n := rfl

lemma flow_density_sum (c : Flows) : Q.flow L c = ∑ i : Fin L, Q.flowDensity i c := by
  rw [Q.flow_sum]
  simp only [chargeAt, Finset.smul_sum]
  exact Finset.sum_comm

theorem flow_local (c : Flows) (i : Fin L) : Local i (width c) (Q.flowDensity i c) := by
  intro X hx
  change Commute X (∑ n ∈ c.support, c n • Q.densityAt n i)
  refine Commute.sum_right _ _ _ fun n hn => ?_
  exact ((Q.local_densityAt i n).widen (width_le.mp le_rfl n hn) X hx).smul_right _

theorem flow_successor (c : Flows) :
    Q.flow L (shift c) = -Complex.I • ∑ i : Fin L, Q.flowMotion i c := by
  have he : shift c = ∑ n ∈ c.support, c n • axis (n+1) := by
    conv_lhs => arg 2; rw [← axis_expansion c]
    simp only [map_sum, map_smul, shift_axis]
  rw [he, map_sum]
  simp only [map_smul, Q.flow_axis, Q.motion_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  change _ = -Complex.I • ∑ n ∈ c.support, c n • Q.motion n i
  rw [Finset.smul_sum]
  exact sum_congr rfl fun n _ => smul_comm _ _ _

variable [NeZero d]

theorem flow_herm (c : Flows) : (Q.flow L c)ᴴ = Q.flow L c := by
  simp only [Q.flow_sum, conjTranspose_sum, conjTranspose_smul, star_trivial, Q.chargeAt_herm]

theorem flowDensity_herm (c : Flows) (i : Fin L) : (Q.flowDensity i c)ᴴ = Q.flowDensity i c := by
  change (∑ n ∈ c.support, c n • Q.densityAt n i)ᴴ = ∑ n ∈ c.support, c n • Q.densityAt n i
  simp only [conjTranspose_sum, conjTranspose_smul, star_trivial, Q.densityAt_herm]

theorem flowDensity_spin (c : Flows) (i : Fin L) (a : Fin N) :
    Commute (Q.flowDensity i c) (charge (V.T a)) :=
  Commute.sum_left c.support (fun n => c n • Q.densityAt n i) _
    fun n _ => (Q.densityAt_spin n i a).smul_left _

theorem flowDensity_direction (c : Flows) (i : Fin L) (v : Fin N → ℝ) :
    Commute (Q.flowDensity i c) (charge (V.act v)) :=
  Commute.sum_left c.support (fun n => c n • Q.densityAt n i) _
    fun n _ => (Q.densityAt_direction n i v).smul_left _

theorem flow_spin (c : Flows) (a : Fin N) : Commute (Q.flow L c) (charge (V.T a)) := by
  rw [Q.flow_density_sum]
  exact Commute.sum_left _ _ _ fun i _ => Q.flowDensity_spin c i a

theorem flow_direction (c : Flows) (v : Fin N → ℝ) : Commute (Q.flow L c) (charge (V.act v)) := by
  rw [Q.flow_sum]
  exact Commute.sum_left _ _ _ fun n _ => (Q.chargeAt_direction n v).smul_left _

theorem flow_commute {c b : Flows} (hc : width c ≤ L) (hb : width b ≤ L) :
    Commute (Q.flow L c) (Q.flow L b) := by
  rw [Q.flow_sum, Q.flow_sum]
  exact Commute.sum_left _ _ _ fun n hn => Commute.sum_right _ _ _ fun m hm =>
    ((Q.hierarchy_commute (width_le.mp hc n hn) (width_le.mp hb m hm)).smul_left _).smul_right _

theorem flow_boost (hL : 4 ≤ L) {c : Flows} (hc : width c + 1 ≤ L) :
    Boost (link hL Q.h8) (Q.flow L c) (fun i => Q.flowMotion i c) (2 * width c) where
  motion i := by
    rw [Q.flow_sum, map_sum]
    change _ = (∑ n ∈ c.support, c n • Q.motion n i) - ∑ n ∈ c.support, c n • Q.motion n (i+1)
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    have h : n+2 ≤ width c := width_le.mp le_rfl n hn
    have he := Q.motion_identity hL (show n+3 ≤ L by omega) i
    rw [← smul_sub, ← he]
    rw [ad_apply, ad_apply, mul_smul_comm, smul_mul_assoc, smul_sub]
  band := by
    intro i j hij
    refine Commute.sum_right c.support (fun n => c n • Q.motion n j) _ fun n hn => ?_
    have h : n+2 ≤ width c := width_le.mp le_rfl n hn
    exact (Q.motion_range hL Q.h8 n (hij.mono (by omega))).smul_right _

end RationalSquare

end Kpz.Yangian
