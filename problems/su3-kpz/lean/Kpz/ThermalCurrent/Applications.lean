import Kpz.ThermalCurrent.Bond
import Kpz.ThermalState.BulkOverlap
import Kpz.Yangian.Families
import Kpz.LaxFamily.WedgeDual
import Kpz.Profile.ScatterFluctuation

/-!
# Applying the ordered-pair criterion to matrices

The test has a formulation in which one specifies just the bond, the
observed matrix and the endpoint coefficient. For permutation exchange
and the exterior powers its hypotheses are verified for every nonzero
traceless Hermitian generator. In particular the overlap is strictly
positive at every real inverse temperature in this normalization.

The statements about large time additionally use the physical packet
and response estimates. Both concern the specified matrices in the
zero-field state. No choice of Lie algebra basis occurs in them.
-/

noncomputable section

open Matrix Filter Topology

namespace Kpz.ThermalCurrent

open ThermalTransport ThermalState Lax LaxFamily Setting Yangian

variable {N d n a : ℕ} [NeZero d] [NeZero n] {G : LieAlg N} {V : Rep G (Fin d)}
  {η : Bond d} {q : One d} {σ β : ℝ}

/-- The local hypotheses in Theorem 1.1. The Lie algebra and its
representation may be chosen to fit the matrices. -/
def Passes (η : Bond d) (q : One d) (σ : ℝ) : Prop :=
  σ ≠ 0 ∧ q ≠ 0 ∧ ∃ (N : ℕ) (G : LieAlg N) (V : Rep G (Fin d)) (h : Two d) (v : Fin N → ℝ),
    η.h = toCfg h ∧ Invariant V h ∧ V.act v = q ∧ Test V h σ q

theorem passes_of_direction {h : Two d} {y v : Fin N → ℝ}
    (he : η.h = toCfg h) (hi : Invariant V h) (hy : y ≠ 0)
    (ht : Test V h σ (V.act y)) (hσ : σ ≠ 0) (hv : V.act v ≠ 0) :
    Passes η (V.act v) σ :=
  ⟨hσ,hv,N,G,V,h,v,he,hi,rfl,ht.all hi hy v⟩

/-- The swap bond on d colours works for every traceless Hermitian
matrix, whether or not it is diagonal in the site basis. -/
theorem permutation_passes (hd : 2 ≤ d) (hh : q.IsHermitian) (ht : trace q = 0)
    (hn : q ≠ 0) : Passes (swapBond d) q 1 := by
  obtain ⟨S,hS,hP,h,_⟩ := permutation_exists hd
  obtain ⟨v,hv⟩ := Profile.Scatter.exists_site_charge hS hh ht
  refine ⟨one_ne_zero,hn,_,S.𝔤,S.V,S.h,v,?_,S.h_inv,hv,?_⟩
  · rw [hP,toCfg_swapM,swapBond_h]
  · rw [← hv]
    exact h v

/-- The exterior-power bond in a specified ordering of the subsets. -/
def exteriorBond (w : Fin n ≃ WIdx d a) (ha : a ≤ d) : Bond n :=
  Bond.ofHerm (toCfg (wedgeBond w)) (by rw [toCfg_conjTranspose,wedgeBond_herm w ha])

omit [NeZero d] in
/-- Every proper nonzero exterior power has the same endpoint
coefficient as the defining representation. -/
theorem exterior_passes (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a+1 ≤ d)
    (hh : q.IsHermitian) (ht : trace q = 0) (hn : q ≠ 0) :
    Passes (exteriorBond w (by omega)) (wedgeOf w q) 1 := by
  have hd : 2 ≤ d := by omega
  obtain ⟨S,hS,_,_,_⟩ := permutation_exists hd
  obtain ⟨v,hv⟩ := Profile.Scatter.exists_site_charge hS hh ht
  have hv' : v ≠ 0 := by
    intro hc
    rw [hc,S.V.act_zero] at hv
    exact hn hv.symm
  let W := wedgeSetting w S.V hd ha had hS
  have hW : ∀ b, W.V.T b = wedgeOf w (S.V.T b) := fun b => rfl
  have he : W.V.act v = wedgeOf w q := (wedge_act (S := W) S.V w hW v).trans (congrArg _ hv)
  have hx : Test W.V W.h 1 (W.V.act v) := exterior_test (S := W) S.V w ha had hS hW rfl v
  rw [← he]
  exact passes_of_direction rfl W.h_inv hv' hx one_ne_zero (W.V.act_ne_zero W.cV_pos _ hv')

/-- The coefficient measured by the ordered-pair response is a
susceptibility integral, expressed without a choice of basis. -/
def weight (η : Bond d) (q : One d) (σ β : ℝ) :=
  σ * meanSusceptibility (susceptibility η q) β

/-- Both orders of taking the thermodynamic limit give the same
nonzero answer, with the sign of the two-site coefficient. -/
theorem Passes.overlap (h : Passes η q σ) (β : ℝ) :
    0 < σ * weight η q σ β ∧
    ∃ (N : ℕ) (G : LieAlg N) (V : Rep G (Fin d)) (v : Fin N → ℝ),
      V.act v = q ∧
      Tendsto (chainOverlap V η v β) atTop (𝓝 (weight η q σ β : ℂ)) ∧
      Tendsto (bulkOverlap V η v β) atTop (𝓝 (weight η q σ β : ℂ)) := by
  obtain ⟨hσ,hn,N,G,V,H,v,he,hi,rfl,ht⟩ := h
  have hv : v ≠ 0 := fun hv => hn (hv ▸ V.act_zero)
  refine ⟨?_,N,G,V,v,rfl,?_,?_⟩
  · rw [weight, ← mul_assoc, ← sq]
    exact mul_pos (sq_pos_of_ne_zero hσ) (mean_susceptibility_pos he hi hn β)
  · simpa only [weight,Complex.ofReal_mul] using free_overlap he hi hv ht v β
  · simpa only [weight,Complex.ofReal_mul] using bulk_overlap he hi hv ht v β

/-- Equilibrium positivity and the infinite-volume two-point and
transfer limits need only the local test. -/
theorem Passes.limits (h : Passes η q σ) (β : ℝ) :
    0 < susceptibility η q β ∧
    ∃ (hc : η.Conserves q) (ht : trace q = 0) (hn : q ≠ 0),
      let A := thermalCharge η β q hc ht hn
      (∀ t x, Tendsto (finiteSpin η β q t x) atTop (𝓝 (A.correlation.C t x))) ∧
      (∀ t, Tendsto (finiteTransfer η β q t) atTop (𝓝 (‖A.dynamics.transfer t‖^2))) := by
  obtain ⟨_,hn,N,G,V,H,v,he,hi,rfl,_⟩ := h
  exact ⟨ThermalState.susceptibility_pos he hi hn β, invariant_conserves he hi v,
    V.trace_act v,hn,invariant_spin_limit he hi v hn β,invariant_transfer_limit he hi v hn β⟩

/-- The full set of transport powers for a specified physical spin.
The spatial and transfer measurements are stated directly as limits
of open-chain Gibbs expectations. -/
def ThreeHalves (η : Bond d) (q : One d) (β : ℝ) : Prop :=
  0 < susceptibility η q β ∧
  (∃ (hc : η.Conserves q) (ht : trace q = 0) (hn : q ≠ 0),
    let A := thermalCharge η β q hc ht hn
    (∀ t x, Tendsto (finiteSpin η β q t x) atTop (𝓝 (A.correlation.C t x))) ∧
    (∀ t, Tendsto (finiteTransfer η β q t) atTop (𝓝 (‖A.dynamics.transfer t‖^2))) ∧
    Laws A.spectrum.symm A.correlation) ∧
  (∀ p : ℝ, 0 < p → p ≤ 2 →
    Tendsto (fun t => Real.log (physicalMoment η β q p t) / Real.log t)
      atTop (𝓝 (2*p/3))) ∧
  Tendsto (fun t => Real.log (limUnder atTop (finiteTransfer η β q t)) / Real.log t)
    atTop (𝓝 (2/3))

/-- The transport conclusion for every realization of the local
test, given the two physical scattering estimates. -/
theorem Passes.transport (h : Passes η q σ)
    (hu : (GibbsLimit.canonical η β).PhysicalPackets q)
    (hr : (GibbsLimit.canonical η β).PhysicalResponses q (weight η q σ β)) :
    ThreeHalves η q β := by
  obtain ⟨hσ,hn,N,G,V,H,v,he,hi,rfl,ht⟩ := h
  have hv : v ≠ 0 := fun hv => hn (hv ▸ V.act_zero)
  have hr' : (GibbsLimit.canonical η β).PhysicalResponses (V.act v)
      (limUnder atTop (chainOverlap V η v β)) := by
    rw [(free_overlap he hi hv ht v β).limUnder_eq]
    simpa only [weight,Complex.ofReal_mul] using hr
  exact ⟨ThermalState.susceptibility_pos he hi hn β,
    ⟨invariant_conserves he hi v,V.trace_act v,hn,
      invariant_spin_limit he hi v hn β,invariant_transfer_limit he hi v hn β,
      bond_laws he hi hv ht hσ hn hu hr'⟩,
    open_exponents he hi hv ht hσ hn hu hr'⟩

end Kpz.ThermalCurrent
