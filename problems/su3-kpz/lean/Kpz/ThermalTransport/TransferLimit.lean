import Kpz.ThermalTransport.Canonical
import Kpz.ThermalTransport.Integrated

/-!
# The open-chain observable in the transfer law

The limit of the variance of the actual charge lost by the left half
of a finite chain is the squared norm of the integrated current in the
thermal Hilbert space. The volume limit is taken at each fixed time.
The long-time exponent then follows from the thermal transport laws.
-/

noncomputable section

open Filter Matrix Kpz.Setting Kpz.Yangian Kpz.Lax Kpz.LaxFamily Kpz.ThermalState Kpz.Singlet
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

/-- Variance of the transfer across the center of the open interval. -/
def finiteTransfer (η : Bond d) (β : ℝ) (q : One d) (t : ℝ) (n : ℕ) :=
  transferVariance (chainH η n) (chainQ q n) β t

/-- The same transfer in the equilibrium state with field `f`. -/
def polarTransfer (η : Bond d) (β : ℝ) (f q : One d) (t : ℝ) (n : ℕ) :=
  transferVariance (chainH η n) (chainQ q n) 1 t (fieldEnergy η β f (edges n))

theorem polarTransfer_zero (q : One d) (t : ℝ) :
    polarTransfer η β 0 q t = finiteTransfer η β q t := by
  funext n
  rw [polarTransfer,finiteTransfer,transferVariance,transferVariance,fieldEnergy_zero,gibbs_scale]
  rfl

namespace GibbsLimit


variable {f : One d} (G : GibbsLimit η β f)

/-- Only a local current enters the time integral. Its finite-volume
norm is uniformly controlled by the static covariance. -/
theorem integrated_field_limit (v : Loc d) (t : ℝ) :
    Tendsto (fun n => squareIntegral (fun u => (fieldPair η β f n v v u).re) t) atTop
      (𝓝 (squareIntegral
        (fun u => (⟪G.form.embed v,G.form.U u (G.form.embed v)⟫_ℂ).re) t)) := by
  refine squareIntegral_tendsto (B := ‖G.form.embed v‖ * ‖G.form.embed v‖ + 1)
    (fun n => ?_) (fun u => (Complex.continuous_re.tendsto _).comp
      (G.tendsto_field_pair v v u)) ?_ t
  · have hc : Continuous (fieldPair η β f n v v) := continuous_iff_continuousAt.mpr
      fun u => (covariance_deriv _ _ _ _ _ u).continuousAt
    exact Complex.continuous_re.comp hc
  · filter_upwards [G.eventually_field_bound v v] with n hn u
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hn u)

theorem polarTransfer_limit (q : One d) (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (hj : ∀ n, ThermalState.current (chainH η n) (chainQ q n) = chainJ η q n) (t : ℝ) :
    Tendsto (polarTransfer η β f q t) atTop (𝓝 (‖(G.charge q hc hp).dynamics.transfer t‖^2)) := by
  rw [Charge.transfer_integral]
  apply (G.integrated_field_limit (spinCurrent η q) t).congr'
  filter_upwards with n
  rw [polarTransfer,transferVariance_integral_of_commute _ _ _ (chain_Hermitian _ _)
    (G.field_herm _) (G.field_commute _),hj]
  simp only [fieldPair,inBox_current hc]

theorem integrated_open_limit (G : GibbsLimit η β) (v : Loc d) (t : ℝ) :
    Tendsto (fun n => squareIntegral (fun u => (openPair η β n v v u).re) t) atTop
      (𝓝 (squareIntegral
        (fun u => (⟪G.form.embed v,G.form.U u (G.form.embed v)⟫_ℂ).re) t)) := by
  simpa only [fieldPair_zero] using G.integrated_field_limit v t

theorem finiteTransfer_limit (G : GibbsLimit η β) (q : One d) (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (hj : ∀ n, ThermalState.current (chainH η n) (chainQ q n) = chainJ η q n) (t : ℝ) :
    Tendsto (finiteTransfer η β q t) atTop (𝓝 (‖(G.charge q hc hp).dynamics.transfer t‖^2)) := by
  rw [← polarTransfer_zero]
  exact G.polarTransfer_limit q hc hp hj t

end GibbsLimit


variable {N : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)} {h : Two d}

/-- Thermodynamic limit at every fixed time, without a scattering
hypothesis or a transport ansatz. -/
theorem invariant_transfer_limit (he : η.h = toCfg h) (hi : Invariant V h)
    (v : Fin N → ℝ) (hv : V.act v ≠ 0) (β t : ℝ) :
    Tendsto (finiteTransfer η β (V.act v) t) atTop
      (𝓝 (‖(thermalCharge η β (V.act v) (invariant_conserves he hi v)
        (V.trace_act v) hv).dynamics.transfer t‖^2)) :=
  (GibbsLimit.canonical η β).finiteTransfer_limit _ (invariant_conserves he hi v)
    ((GibbsLimit.canonical η β).susceptibility_positive _ (V.trace_act v) hv)
    (chain_current he hi v) t

/-- The exponent applies to the half-chain transfer measured in a Gibbs
state, in the order of limits used for the infinite chain. -/
theorem Laws.finiteTransfer (he : η.h = toCfg h) (hi : Invariant V h)
    (v : Fin N → ℝ) (hv : V.act v ≠ 0) {X : Spectrum}
    (hl : Laws X (thermalCharge η β (V.act v) (invariant_conserves he hi v)
      (V.trace_act v) hv).correlation) :
    Tendsto (fun t => Real.log (limUnder atTop (finiteTransfer η β (V.act v) t)) / Real.log t)
      atTop (𝓝 (2/3)) := by
  simp_rw [fun t => (invariant_transfer_limit he hi v hv β t).limUnder_eq]
  exact hl.transfer _

end Kpz.ThermalTransport

