import Kpz.ThermalFlow.MeasuredCurrent
import Kpz.ThermalFlow.MeasuredTransfer
import Kpz.ThermalFlow.PeriodicPair

/-!
# Thermal transport as measured in a finite-range chain

A single correlation and spectrum account for the spin response
and for the current at zero momentum. Spin correlations are limits
of the specified periodic chain. For the cut observable one uses
open ends and the total spin to the left. The cell length may be
chosen freely above the interaction range of the flow.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalCurrent Kpz.ThermalTransport
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block Periodic RootConstruction

variable {N d m L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v : Fin N → ℝ}

open MeasureTheory Cells

variable {Q : RationalSquare V} {c : Flows} {n : ℕ} [NeZero n]

/-- Observables at a fixed temperature. The linear lower bound,
the upper current estimates and the thermodynamic limits also apply
at a cancellation. -/
structure SiteTransport (A : Obs d (m+1)) (q : One d)
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ n)
    (v : Fin N → ℝ) (β : ℝ) (X : Spectrum) (Y : Correlation) : Prop where
  observable : V.act v = q
  periodic : ∀ b : ℕ, width c < b → ∀ t x,
    Tendsto (fun L : ℕ => (periodicPair A q q β t x (b*L)).re) atTop (𝓝 (Y.C t x))
  susceptibility : Y.χ = Q.susceptibility v (β • c)
  transform : Y.HasTransform X.S
  current : ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun L : ℕ => (Q.countedRing hc β v L).autocorrelation β (n*L:ℕ) t)
      atTop (𝓝 (Y.χ * (charFun (X.I 0) t).re))
  cut : ∀ t, ∃ a : ℝ, Tendsto (finiteTransfer (Q.cellEnergy hc) β (cellSpin q n) t) atTop (𝓝 a)
  linear : ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in atTop, a*t ≤ Y.moment 2 t
  upper : UpperArc X.currentMass
  lower : β ∉ Q.thermalZeros c → LowerArc X.currentMass
  transfer : β ∉ Q.thermalZeros c →
    Tendsto (fun t => Real.log (limUnder atTop
      (finiteTransfer (Q.cellEnergy hc) β (cellSpin q n) t)) / Real.log t) atTop (𝓝 (2/3))

namespace SiteTransport

variable {q : One d} {hc : width c + 1 ≤ n} {β : ℝ} {X : Spectrum} {Y : Correlation}
  (H : SiteTransport A q Q hc v β X Y)
include H

theorem laws (hb : β ∉ Q.thermalZeros c) : Laws X Y :=
  ThermalTransport.laws H.transform ⟨H.upper,H.lower hb⟩

theorem spatial_upper {p δ : ℝ} (hp : 0 < p) (hp' : p ≤ 2) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → Y.moment p t ≤ C * t^((2/3+δ)*p) :=
  Y.spatial_upper H.transform H.upper hp hp' hd

end SiteTransport

theorem site_transport (hz : ntr A = 0) (ha : Ends (fun L => F L - interval A L))
    (he : Ends (fun L => F L - combination (Density Q) L c))
    (hw : width c ≤ m+1) (hn : c ≠ 0) (hr : Q.HierarchyResponses) (hu : Q.HierarchyUpper)
    (hc : width c + 1 ≤ n) (hv : V.act v ≠ 0) (β : ℝ) :
    SiteTransport A (V.act v) Q hc v β (Q.physicalCharge hc v β hv).spectrum.symm
      (Q.physicalCharge hc v β hv).correlation := by
  let B := Q.physicalCharge hc v β hv
  refine ⟨rfl,?_,Q.physical_susceptibility hc v β hv,B.transform,
    fun _ ht => RationalSquare.counted_spectrum hc v β hv ht,
    fun t => ⟨_,RationalSquare.cell_transfer_tendsto (Q:=Q) hc v β hv t⟩,
    Q.physical_lower hc v β hv (Q.statics v hv) (Q.moment_regular v) hn,
    B.spectrum.symm_upper (hu.upper hc v β hv),?_,hu.measured_transfer hc v β hv hr⟩
  · intro b hb t x
    let _ : NeZero b := ⟨by omega⟩
    rw [Q.cell_independent hc v β hv (show width c + 1 ≤ b from hb)]
    exact periodic_limit hz ha he hw hb hv β t x
  · intro hb
    have hl := mt (Q.mem_thermalZeros v β hv).mpr hb
    exact B.spectrum.symm_lower (hu.arcs hc v β hv hr hl).lower

end Kpz.Yangian.Range
