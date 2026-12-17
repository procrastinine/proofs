import Kpz.YangianBoundary.OrderedOverlap
import Kpz.YangianBoundary.Static

/-!
# The speed threshold for the physical current overlap

A zero below means convergence of the ordinary ordered product
in the infinite chain to zero. The characterization is the same
for every cell length larger than the range of the selected flow.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

theorem ordered_limit_iff (z : ℝ) :
    Tendsto (fun n => bulkValue (Q.cellEnergy hc) β (Q.orderedProduct hc v n))
      atTop (𝓝 (z:ℂ)) ↔ ThermalHierarchy.overlap (Q.moment v) G.Cadj c β = z := by
  constructor
  · intro h
    exact Complex.ofReal_injective (tendsto_nhds_unique (Q.ordered_overlap hc v β) h)
  intro h
  rw [← h]
  exact Q.ordered_overlap hc v β

theorem ordered_zero_iff :
    Tendsto (fun n => bulkValue (Q.cellEnergy hc) β (Q.orderedProduct hc v n))
      atTop (𝓝 0) ↔ ThermalHierarchy.overlap (Q.moment v) G.Cadj c β = 0 := by
  simpa only [Complex.ofReal_zero] using Q.ordered_limit_iff hc v β 0

variable (hv : V.act v ≠ 0)
include hv

theorem ordered_trace :
    Tendsto (fun n => bulkValue (Q.cellEnergy hc) 0 (Q.orderedProduct hc v n))
      atTop (𝓝 ((2 * Q.susceptibility v 0 * c 0:ℝ):ℂ)) :=
  (Q.ordered_limit_iff hc v 0 _).mpr ((Q.statics v hv).trace_overlap c)

theorem ordered_trace_only (hne : c ≠ 0) (hz : c 0 = 0) :
    Tendsto (fun n => bulkValue (Q.cellEnergy hc) β (Q.orderedProduct hc v n))
      atTop (𝓝 0) ↔ β = 0 :=
  (Q.ordered_zero_iff hc v β).trans ((Q.statics v hv).trace_only hne hz β)

theorem ordered_cancellation (hne : c ≠ 0)
    (hz : Tendsto (fun n => bulkValue (Q.cellEnergy hc) β (Q.orderedProduct hc v n))
      atTop (𝓝 0)) :
    deriv (ThermalHierarchy.overlap (Q.moment v) G.Cadj c) β < 0 ∧
      (∀ t, Tendsto (fun n => bulkValue (Q.cellEnergy hc) t (Q.orderedProduct hc v n))
        atTop (𝓝 0) ↔ t = β) ∧ (0 < β ↔ 0 < c 0) ∧ (β < 0 ↔ c 0 < 0) := by
  obtain ⟨hd,hu,h⟩ := (Q.statics v hv).cancellation hne ((Q.ordered_zero_iff hc v β).mp hz)
  exact ⟨hd,fun t => (Q.ordered_zero_iff hc v t).trans (hu t),h⟩

theorem ordered_threshold_iff (hne : c ≠ 0) {h : ℝ} (hh : 0 < h)
    (hw : width (h • axis 0 + shift c) + 1 ≤ m) :
    (∃ β : ℝ, 0 < β ∧ Tendsto
      (fun n => bulkValue (Q.cellEnergy hw) β (Q.orderedProduct hw v n)) atTop (𝓝 0)) ↔
    h < threshold (Q.susceptibility v) (Q.drift v c) := by
  simp only [Q.ordered_zero_iff]
  exact Q.threshold_iff v hv hne hh

theorem ordered_above_threshold (hne : c ≠ 0) {h : ℝ}
    (hh : threshold (Q.susceptibility v) (Q.drift v c) ≤ h)
    (hw : width (h • axis 0 + shift c) + 1 ≤ m) :
    ∃ a : ℝ, 0 < a ∧ Tendsto
      (fun n => bulkValue (Q.cellEnergy hw) β (Q.orderedProduct hw v n)) atTop (𝓝 (a:ℂ)) :=
  ⟨_,(Q.threshold_test v hv hne).above hh β,Q.ordered_overlap hw v β⟩

end Kpz.Yangian.RationalSquare
