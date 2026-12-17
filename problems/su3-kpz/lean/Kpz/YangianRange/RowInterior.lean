import Kpz.YangianRange.RowContinuation
import Kpz.YangianRange.RowTelescope
import Kpz.YangianRange.Combinations

/-!
# A single local insertion gives conservation in the interior

After telescoping, a large real parameter suffices to test every
interior pair. Analytic continuation and regularity of the physical
row then identify its derivative on all sites away from the ends.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.Setting Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Row
open Periodic Cells

variable {N d n L m k : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d]

variable (Q : RationalSquare V)

def physicalGate (t : ℝ) : Gate (Fin d) d :=
  ⟨Q.R t,(Q.labels.unitary t).1,(Q.labels.unitary t).2⟩

lemma walk_gate [NeZero L] (t : ℝ) (hn : n ≤ L) :
    walk Q (0:Fin L) n t = (physicalGate Q t).Uk n := by
  induction n with
  | zero => rw [walk_zero, Gate.Uk]
  | succ n ih =>
    have hj : (n : Fin L) = ⟨n,hn⟩ := Fin.ext (by
      rw [Fin.val_natCast, Nat.mod_eq_of_lt hn])
    rw [walk_last]
    dsimp only
    rw [ih (by omega), Gate.Uk_succ _ hn, zero_add, hj]
    rfl

lemma full_gate [NeZero L] (t : ℝ) :
    full Q L t = (physicalGate Q t).Ug := by
  rw [full,walk_gate Q t le_rfl,Gate.Uk_eq_Ug]

variable {A : Obs d (m+1)} {Q}

theorem LocalVariation.tested (h : LocalVariation Q A) [NeZero L] (hL : m ≤ L) :
    Tested Q m (interval A L) := by
  intro O B ho hb u
  refine Weak.continue_axis (M := full Q L) ?_ (analytic_walk Q 0 L) u
  filter_upwards [h] with t ht
  obtain ⟨X,hX⟩ := ht
  rw [full_gate Q t] at hX ⊢
  have hV : Variation (physicalGate Q t) A X := hX
  exact (hV.split hL ho hb).trace_zero (Gate.Ug_unitary _).1 (Gate.Ug_unitary _).2

theorem LocalVariation.conservation (h : LocalVariation Q A) :
    InteriorCommutes (interval A) (interval (toCfg Q.h8)) := by
  refine ⟨m+0+m+2,?_⟩
  filter_upwards [eventually_ge_atTop (m+1)] with L hl
  have : NeZero L := ⟨by omega⟩
  have ha : LocalAction m 0 (interval A L) := fun _ _ _ hx => hx.grow A
  exact local_commutes Q (h.tested (by omega)) ha

theorem LocalVariation.interior (h : LocalVariation Q A) {F : ∀ L, Obs d L}
    (he : Ends (fun L => F L - interval A L)) :
    InteriorCommutes F (interval (toCfg Q.h8)) := by
  simpa only [sub_add_cancel] using (he.interval_commutes (toCfg Q.h8)).add h.conservation

end Kpz.Yangian.Range.Row
