import Kpz.ThermalRegister.TestSpreading
import Kpz.ThermalRegister.BondAxis
import Kpz.ThermalFlow.QuadraticHierarchy
import Kpz.ThermalCurrent.FrozenBond

/-!
# An ordered-pair test for superdiffusion

For a nonzero coefficient, both the upper estimate and the response
follow from the local test. On the two short-root sites the upper
estimate comes from the exchange member of the hierarchy, using the
same spectrum in site coordinates. The result refers to the original
spin and coupling at each finite real inverse temperature.
-/

noncomputable section

open Matrix Filter Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.ThermalTransport
open Kpz.Setting Kpz.ThermalState Kpz.Yangian.RootConstruction
open scoped Topology

namespace Kpz.ThermalCurrent.Passes

variable {d : ℕ} [NeZero d] {η : Bond d} {q : One d} {σ : ℝ}
    (h : Passes η q σ)

include h

theorem upper (β : ℝ) : (GibbsLimit.canonical η β).SpinUpper q := by
  obtain ⟨hs,hn,_,_,V,k,v,he,hi,rfl,ht⟩ := h
  have hv : v ≠ 0 := fun e => hn (by rw [e,V.act_zero])
  have hd := Kpz.Experiment.two_le_of_traceless hn (V.trace_act v)
  rcases (RootConstruction.estimates hd he hi hv hs ht hn β).2 with hu|⟨t,hp,_,ha,⟨Q⟩⟩
  · exact hu.spinUpper
  have hh : kᴴ = k := by
    apply (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
    change toCfg kᴴ = toCfg k
    rw [← toCfg_conjTranspose,← he,η.herm]
  have ht' := Rescale.test hp.ne' ht
  rw [← Rescale.observable hp.ne' V v] at ht'
  have hu : Q.HierarchyUpper := ha.hierarchy_upper Q
  have hnew := hu.bond he (Rescale.invariant hp.ne' hi) hh
    (smul_ne_zero (inv_ne_zero hp.ne') hv) ht' (GibbsLimit.canonical η β)
    ((Rescale.observable hp.ne' V v).trans_ne hn)
  rw [Rescale.observable] at hnew
  exact hnew

/-- The uniform upper arc and the lower arc on the shrinking
momentum interval, for the unsymmetrized current. -/
theorem arcs (β : ℝ) (hc : η.Conserves q)
    (hp : 0 < (GibbsLimit.canonical η β).susceptibility q) :
    Arcs ((GibbsLimit.canonical η β).charge q hc hp).spectrum.currentMass := by
  have hn := right_ne_zero_of_mul (ne_of_gt (h.overlap β).1)
  exact (((h.responses β).responses hc hp).overlap (Complex.ofReal_ne_zero.mpr hn)).arcs
    (Charge.weak _) (h.upper β hc hp)

/-- The spatial, current, frequency and transferred-spin laws for the
specified physical spin, with both thermodynamic limits. -/
theorem threeHalves (β : ℝ) : ThreeHalves η q β := by
  obtain ⟨hχ,hc,ht,hn,hs,hf⟩ := h.limits β
  let A := thermalCharge η β q hc ht hn
  have hl : Laws A.spectrum.symm A.correlation :=
    A.laws (h.arcs β hc ((GibbsLimit.canonical η β).susceptibility_positive q ht hn))
  refine ⟨hχ,⟨hc,ht,hn,hs,hf,hl⟩,?_,?_⟩
  · intro p hp hp'
    simp_rw [physicalMoment,fun t x => (hs t x).limUnder_eq]
    simpa only [Correlation.moment_eq,Correlation.χ] using hl.spatial p hp hp'
  simp_rw [fun t => (hf t).limUnder_eq]
  exact hl.transfer A.dynamics

end Kpz.ThermalCurrent.Passes

namespace Kpz.Yangian

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {η : Bond d} {k : Two d} {σ : ℝ} {y v : Fin N → ℝ}

/-- The tested direction and the measured direction may differ. -/
theorem Test.threeHalves (ht : Test V k σ (V.act y)) (he : η.h = toCfg k)
    (hi : Invariant V k) (hy : y ≠ 0) (hσ : σ ≠ 0) (hv : V.act v ≠ 0) (β : ℝ) :
    ThreeHalves η (V.act v) β :=
  (passes_of_direction he hi hy ht hσ hv).threeHalves β

/-- Theorem 1.1. One nonzero physical spin satisfying the two-site
equation suffices for all nonzero spin directions at every real
inverse temperature. -/
theorem Test.all_threeHalves (ht : Test V k σ (V.act y)) (he : η.h = toCfg k)
    (hi : Invariant V k) (hy : V.act y ≠ 0) (hσ : σ ≠ 0) :
    ∀ v : Fin N → ℝ, v ≠ 0 → ∀ β : ℝ, ThreeHalves η (V.act v) β := by
  have hd := Kpz.Experiment.two_le_of_traceless hy (V.trace_act y)
  have hc := V.cT_pos ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  intro v hv
  exact ht.threeHalves he hi (fun h => hy (by rw [h,V.act_zero])) hσ (V.act_ne_zero hc v hv)

/-- For a solution of the local equation the coefficient detects
exactly whether there is transport. At zero it is a scalar bond. -/
theorem Test.transport_iff (ht : Test V k σ (V.act y)) (he : η.h = toCfg k)
    (hi : Invariant V k) (hy : y ≠ 0) (hv : V.act v ≠ 0) (β : ℝ) :
    ThreeHalves η (V.act v) β ↔ σ ≠ 0 := by
  refine ⟨fun h hz => ?_,fun hs => ht.threeHalves he hi hy hs hv β⟩
  subst σ
  exact (zero_test_no_transport he hi hy ht _ _).2.2.2 h

/-- A second formulation uses the subextensive squared norm in
one direction on open intervals. It implies invariance, so the
interaction need not be assumed invariant in advance. -/
theorem Small.threeHalves (hs : Small (size V η (V.act y))) (he : η.h = toCfg k)
    (hn : ∀ z : ℂ, k ≠ z • 1) (hy : V.act y ≠ 0) :
    ∀ v : Fin N → ℝ, v ≠ 0 → ∀ β : ℝ, ThreeHalves η (V.act v) β := by
  have hd := Kpz.Experiment.two_le_of_traceless hy (V.trace_act y)
  have hc := V.cT_pos ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  have hx : y ≠ 0 := fun h => hy (by rw [h,V.act_zero])
  obtain ⟨σ,hσ,ht⟩ := (open_criterion he hc hn hx).mp hs
  exact (ht y).all_threeHalves he (hs.invariant he hc hx) hy hσ

end Kpz.Yangian
