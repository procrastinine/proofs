import Kpz.YangianBoundary.OrderedThreshold
import Kpz.ThermalHierarchy.StationaryDirection

/-!
# A single velocity test for both signs of the exchange

Measure the speed of the flow one step before the higher terms of the
Hamiltonian. A reversal in any equilibrium state decides whether the
ordinary current overlap vanishes at some finite inverse temperature.
-/

noncomputable section
open Filter Topology Kpz.LaxFamily Kpz.ThermalState Kpz.ThermalHierarchy

namespace Kpz.Yangian.RationalSquare
open Cells Periodic

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (hv : V.act v ≠ 0)

include hv

omit [NeZero m] in
theorem exceptional_iff (h : ℝ) (c : Flows) :
    (∃ β, ThermalHierarchy.overlap (Q.moment v) G.Cadj (h • axis 0 + shift c) β = 0) ↔
      h = 0 ∨ ∃ x, h * (h + Q.drift v c x / Q.susceptibility v x) < 0 :=
  (Q.microscopic_drift v).cancellation_iff (Q.statics v hv) (Q.moment_regular v) h c

theorem ordered_exceptional_iff (h : ℝ) (c : Flows)
    (hw : width (h • axis 0 + shift c) + 1 ≤ m) :
    (∃ β, Tendsto (fun n => bulkValue (Q.cellEnergy hw) β (Q.orderedProduct hw v n))
      atTop (𝓝 0)) ↔ h = 0 ∨ ∃ x, h * (h + Q.drift v c x / Q.susceptibility v x) < 0 := by
  simp only [Q.ordered_zero_iff]
  exact Q.exceptional_iff v hv h c

theorem ordered_velocity_match (h : ℝ) (c : Flows)
    (hw : width (h • axis 0 + shift c) + 1 ≤ m) :
    (∃ β, Tendsto (fun n => bulkValue (Q.cellEnergy hw) β (Q.orderedProduct hw v n))
      atTop (𝓝 0)) ↔ ∃ x, Q.drift v c x / Q.susceptibility v x = -h := by
  simp only [Q.ordered_zero_iff]
  exact (Q.microscopic_drift v).stationary_test (Q.statics v hv) (Q.moment_regular v) h c

theorem ordered_turning_point (h : ℝ) (c : Flows)
    (hw : width (h • axis 0 + shift c) + 1 ≤ m) (hd : h • axis 0 + shift c ≠ 0)
    {β : ℝ} (hβ : Tendsto
      (fun n => bulkValue (Q.cellEnergy hw) β (Q.orderedProduct hw v n)) atTop (𝓝 0)) :
    let d := h • axis 0 + shift c
    ∃ t : ℝ, (∀ s : ℝ, Q.drift v c (s • d) / Q.susceptibility v (s • d) = -h ↔ s = t) ∧
      ((β = 0 ∧ t = 0) ∨ t ∈ Set.Ioo 0 β ∨ t ∈ Set.Ioo β 0) :=
  (Q.microscopic_drift v).match_on_line (Q.statics v hv) (Q.moment_regular v) hd
    ((Q.ordered_zero_iff hw v β).mp hβ)

theorem exchange_no_exception {h : ℝ} (hh : h ≠ 0) (hw : width (h • axis 0) + 1 ≤ m) :
    ¬∃ β, Tendsto (fun n => bulkValue (Q.cellEnergy hw) β (Q.orderedProduct hw v n))
      atTop (𝓝 0) := by
  simp only [Q.ordered_zero_iff]
  have hc := Q.exceptional_iff v hv h 0
  simp only [map_zero,add_zero,Pi.zero_apply,zero_div,or_iff_right hh] at hc
  exact fun he => (hc.mp he).elim fun _ hp => (mul_self_nonneg h).not_gt hp

end Kpz.Yangian.RationalSquare
