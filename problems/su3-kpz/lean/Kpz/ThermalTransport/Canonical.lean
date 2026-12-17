import Kpz.ThermalTransport.State
import Kpz.ThermalTransport.StaticMass

/-!
# Thermal transport observables for every finite temperature

The open-chain Gibbs state determines the static and dynamic pairings.
The canonical construction requires only the bond and a real inverse
temperature. A nonzero traceless charge conserved by that bond then
defines normalized spin and current spectra. The spin susceptibility
is strictly positive by the finite-chain coercivity estimate.
-/

noncomputable section

open Filter Matrix Kpz.Setting Kpz.Yangian Kpz.Lax Kpz.LaxFamily Kpz.ThermalState Kpz.Singlet
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

namespace GibbsLimit

theorem same_covariance (G F : GibbsLimit η β) : G.Q = F.Q := by
  funext v w
  exact tendsto_nhds_unique (G.converges v w 0) (F.converges v w 0)

theorem same_dynamics (G F : GibbsLimit η β) (v w : Loc d) (t : ℝ) :
    ⟪G.form.embed v,G.form.U t (G.form.embed w)⟫_ℂ =
      ⟪F.form.embed v,F.form.U t (F.form.embed w)⟫_ℂ :=
  tendsto_nhds_unique (G.tendsto_open_pair v w t) (F.tendsto_open_pair v w t)

theorem correlation_limit (G : GibbsLimit η β) (q : One d) (hc : η.Conserves q)
    (hp : 0 < G.susceptibility q) (t : ℝ) (x : ℤ) :
    Tendsto (fun n => (openPair η β n (spinDensity q) (translate x (spinDensity q)) t).re)
      atTop (𝓝 ((G.charge q hc hp).correlation.C t x)) := by
  have h := G.tendsto_open_pair (spinDensity q) (translate x (spinDensity q)) t
  rw [← G.form.T_embed,← G.form.commute] at h
  exact (Complex.continuous_re.tendsto _).comp h

end GibbsLimit

/-- A conserved spin at a fixed real temperature, with the susceptibility
and both spectral measures obtained from the open-chain Gibbs state. -/
def thermalCharge (η : Bond d) (β : ℝ) (q : One d)
    (hc : η.Conserves q) (hq : trace q = 0) (hne : q ≠ 0) :
    Charge (GibbsLimit.canonical η β).equilibrium :=
  (GibbsLimit.canonical η β).charge q hc
    ((GibbsLimit.canonical η β).susceptibility_positive q hq hne)

/-- Real part of the ordinary two-spin function in the finite interval.
Once the box contains x the second insertion is exactly a single-site
matrix at offset x from the middle. -/
def finiteSpin (η : Bond d) (β : ℝ) (q : One d) (t : ℝ) (x : ℤ) (n : ℕ) :=
  (gibbs (chainH η n) β (loc (middle n).castSucc q *
    evo (chainH η n) t (inBox n 0 (translate x (spinDensity q))))).re

/-- For a Hermitian spin with zero equilibrium mean this is the
symmetrized physical two-point function. -/
theorem GibbsLimit.finiteSpin_limit (G : GibbsLimit η β) (q : One d) (hc : η.Conserves q)
    (hp : 0 < G.susceptibility q) (hq : qᴴ = q)
    (hz : ∀ n, gibbs (chainH η n) β (loc (middle n).castSucc q) = 0)
    (t : ℝ) (x : ℤ) :
    Tendsto (finiteSpin η β q t x) atTop (𝓝 ((G.charge q hc hp).correlation.C t x)) := by
  apply (G.correlation_limit q hc hp t x).congr'
  filter_upwards with n
  rw [openPair,covariance,connected,inBox_spin,conjTranspose_loc,hq,hz,zero_mul,sub_zero]
  rfl

/-- In the invariant Lie direction the zero mean follows from symmetry.
No thermodynamic estimate is a hypothesis here. -/
theorem invariant_spin_limit {N : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {h : Two d} (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ)
    (hv : V.act v ≠ 0) (β t : ℝ) (x : ℤ) :
    Tendsto (finiteSpin η β (V.act v) t x) atTop
      (𝓝 ((thermalCharge η β (V.act v) (invariant_conserves he hi v)
        (V.trace_act v) hv).correlation.C t x)) :=
  (GibbsLimit.canonical η β).finiteSpin_limit _ (invariant_conserves he hi v)
    ((GibbsLimit.canonical η β).susceptibility_positive _ (V.trace_act v) hv) (V.act_herm v)
    (fun _ => gibbs_loc_act he hi _ _ _ _) t x

end Kpz.ThermalTransport

