import Kpz.ThermalCurrent.BlockResponse
import Kpz.ThermalCurrent.Packet
import Kpz.ThermalTransport.Physical
import Kpz.ThermalTransport.TransferLimit
import Kpz.ThermalState.Ward
import Kpz.Yangian.OpenTest

/-!
# From the static spin test to the transport laws

For any conserved charge we first extract both current arcs from two
estimates on registers. For a Yangian bond the coefficient in the
register response can be measured on finite open chains. Its sign
follows from the static Gibbs estimates without an assumption on its
value at the specified temperature.

The concrete spin, current, dynamics and spectra come from the static
connected Gibbs correlations. The Gibbs state is constructed from the bond at the specified inverse
temperature. The remaining estimates concern physical scattering operators.
-/

noncomputable section

open Filter Topology

namespace Kpz.ThermalCurrent

open ThermalTransport ThermalState Lax LaxFamily Setting Yangian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Equilibrium H} (A : Charge E)

theorem register_arcs {L : ℂ} (hu : Averaging A.spectrum.I)
    (hr : Responses A.spectrum.I L) (hl : L ≠ 0) :
    Arcs A.spectrum.currentMass :=
  (hr.overlap hl).arcs A.weak (hu.upper A.weak)

/-- Sufficient estimates expressed only in terms of mixed packets,
one-register responses, and the equilibrium overlap. -/
theorem register_laws {L : ℂ} (hu : Packets A.spectrum.I)
    (hr : Responses A.spectrum.I L) (hl : L ≠ 0) :
    Laws A.spectrum.symm A.correlation :=
  A.laws (register_arcs A hu.rows.averaging hr hl)

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {η : Bond d} {h : Two d} {σ β : ℝ} {y v : Fin N → ℝ}

/-- The actual open-chain Gibbs state is used in both scattering
estimates. There is no Gibbs limit, spectral estimate or nonzero
overlap assumption. -/
theorem bond_laws (he : η.h = toCfg h) (hi : Invariant V h)
    (hy : y ≠ 0) (ht : Test V h σ (V.act y)) (hσ : σ ≠ 0) (hv : V.act v ≠ 0)
    (hu : (GibbsLimit.canonical η β).PhysicalPackets (V.act v))
    (hr : (GibbsLimit.canonical η β).PhysicalResponses (V.act v)
      (limUnder atTop (chainOverlap V η v β))) :
    let spin := thermalCharge η β (V.act v) (invariant_conserves he hi v) (V.trace_act v) hv
    Laws spin.spectrum.symm spin.correlation := by
  obtain ⟨a,_,ha,hlim⟩ := free_overlap_nonzero he hi hy ht hσ hv β
  rw [hlim.limUnder_eq] at hr
  have hp := (GibbsLimit.canonical η β).susceptibility_positive _ (V.trace_act v) hv
  have hc := invariant_conserves he hi v
  exact register_laws _ (hu.packets hc hp) (hr.responses hc hp) (Complex.ofReal_ne_zero.mpr ha)

/-- The spatial increment formed from the actual finite spin functions.
The thermodynamic limit precedes the spatial sum. -/
def physicalMoment (η : Bond d) (β : ℝ) (q : One d) (p t : ℝ) :=
  (∑' x : ℤ, |(x:ℝ)|^p * (limUnder atTop (finiteSpin η β q t x) -
    limUnder atTop (finiteSpin η β q 0 x))) /
    (∑' x : ℤ, limUnder atTop (finiteSpin η β q 0 x))

theorem physicalMoment_eq (he : η.h = toCfg h) (hi : Invariant V h) (hv : V.act v ≠ 0)
    (β p t : ℝ) :
    physicalMoment η β (V.act v) p t =
      (thermalCharge η β (V.act v) (invariant_conserves he hi v) (V.trace_act v) hv).correlation.moment p t := by
  simp_rw [physicalMoment,fun t x => (invariant_spin_limit he hi v hv β t x).limUnder_eq]
  rw [Correlation.moment_eq]
  rfl

/-- Spatial and transfer exponents in the order of limits specified in
un:eq:laws. The frequency and current exponents are in bond_laws. -/
theorem open_exponents (he : η.h = toCfg h) (hi : Invariant V h)
    (hy : y ≠ 0) (ht : Test V h σ (V.act y)) (hσ : σ ≠ 0) (hv : V.act v ≠ 0)
    (hu : (GibbsLimit.canonical η β).PhysicalPackets (V.act v))
    (hr : (GibbsLimit.canonical η β).PhysicalResponses (V.act v)
      (limUnder atTop (chainOverlap V η v β))) :
    (∀ p : ℝ, 0 < p → p ≤ 2 →
      Tendsto (fun t => Real.log (physicalMoment η β (V.act v) p t) / Real.log t)
        atTop (𝓝 (2*p/3))) ∧
    Tendsto (fun t => Real.log (limUnder atTop (finiteTransfer η β (V.act v) t)) / Real.log t)
      atTop (𝓝 (2/3)) := by
  have hl := bond_laws he hi hy ht hσ hv hu hr
  refine ⟨?_,Laws.finiteTransfer he hi v hv hl⟩
  intro p hp hp'
  simp_rw [physicalMoment_eq he hi hv]
  exact hl.spatial p hp hp'

/-- A test using just the size of the open-chain response, with the
same two scattering estimates. Neither invariance nor the direction or
sign of the two-site test has to be specified. -/
theorem laws_of_open (he : η.h = toCfg h) (hV : 0 < V.cT) (hn : ∀ z : ℂ, h ≠ z • 1)
    (hy : y ≠ 0) (hs : Small (size V η (V.act y))) (hv : V.act v ≠ 0)
    (hu : (GibbsLimit.canonical η β).PhysicalPackets (V.act v))
    (hr : (GibbsLimit.canonical η β).PhysicalResponses (V.act v)
      (limUnder atTop (chainOverlap V η v β))) :
    let spin := thermalCharge η β (V.act v)
      (invariant_conserves he (hs.invariant he hV hy) v) (V.trace_act v) hv
    Laws spin.spectrum.symm spin.correlation := by
  obtain ⟨σ,hσ,ht⟩ := (open_criterion he hV hn hy).mp hs
  exact bond_laws he (hs.invariant he hV hy) hy (ht y) hσ hv hu hr

end Kpz.ThermalCurrent
