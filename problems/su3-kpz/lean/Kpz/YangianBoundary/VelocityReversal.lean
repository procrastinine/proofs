import Kpz.YangianBoundary.MicroscopicOverlap
import Kpz.ThermalHierarchy.StationaryDirection
import Kpz.ThermalHierarchy.Reversal

/-!
# Detecting a physical cancellation by a velocity reversal

A test state may be any finite vector of chemical potentials.
At a cancellation the same velocity is attained at a unique point
on the thermal line, strictly between the trace and the exceptional
temperature unless they coincide.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

variable (hv : V.act v ≠ 0) {h : ℝ}
  (hw : width (h • axis 0 + shift c) + 1 ≤ m)

include hv

/-- A single signed test, also valid for a vanishing coefficient
of the exchange. -/
theorem velocity_reversal :
    (∃ β, Tendsto (Q.windowOverlap hw v β) atTop (𝓝 0)) ↔
      h = 0 ∨ ∃ x, h * (h + Q.drift v c x / Q.susceptibility v x) < 0 := by
  simp only [Q.microscopic_zero]
  exact (Q.microscopic_drift v).cancellation_iff (Q.statics v hv) (Q.moment_regular v) h c

theorem velocity_stationary :
    (∃ β, Tendsto (Q.windowOverlap hw v β) atTop (𝓝 0)) ↔
      ∃ x, Q.drift v c x / Q.susceptibility v x = -h := by
  simp only [Q.microscopic_zero]
  exact (Q.microscopic_drift v).stationary_test (Q.statics v hv) (Q.moment_regular v) h c

theorem match_thermal_line (hn : h • axis 0 + shift c ≠ 0)
    (hz : Tendsto (Q.windowOverlap hw v β) atTop (𝓝 0)) :
    let d := h • axis 0 + shift c
    ∃ t : ℝ, (∀ s : ℝ,
        Q.drift v c (s • d) / Q.susceptibility v (s • d) = -h ↔ s = t) ∧
      ((β = 0 ∧ t = 0) ∨ t ∈ Set.Ioo 0 β ∨ t ∈ Set.Ioo β 0) :=
  (Q.microscopic_drift v).match_on_line (Q.statics v hv) (Q.moment_regular v)
    hn ((Q.microscopic_zero hw v β).mp hz)

theorem pure_exchange (hh : h ≠ 0) (hw' : width (h • axis 0) + 1 ≤ m) :
    ¬Tendsto (Q.windowOverlap hw' v β) atTop (𝓝 0) := by
  intro hz
  have hi : ∃ β, ThermalHierarchy.overlap (Q.moment v) G.Cadj
      (h • axis 0 + shift 0) β = 0 := by
    rw [map_zero,add_zero]
    exact ⟨β,(Q.microscopic_zero hw' v β).mp hz⟩
  obtain ⟨x,hx⟩ := ((Q.microscopic_drift v).stationary_test (Q.statics v hv)
    (Q.moment_regular v) h 0).mp hi
  simp only [map_zero,Pi.zero_apply,zero_div,eq_neg_iff_add_eq_zero,
    zero_add] at hx
  exact hh hx

end Kpz.Yangian.RationalSquare
