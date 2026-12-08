import Kpz.Experiment.Wall
import Kpz.Experiment.CountingMomentsVariance
import Kpz.Experiment.AsymmetricTails
import Kpz.Transport.Exponents

/-! Physical observations on the fundamental chain at infinite temperature and zero field. -/
noncomputable section
open Matrix MeasureTheory Filter Real Set
open scoped Topology NNReal
namespace Kpz.Experiment
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Measured transfer in an open chain of 2N sites, or in the thermodynamic limit. -/
def observedTransfer (hH : qᴴ=q) (h0 : q≠0) (hq : trace q=0) (size : Option ℕ) (t : ℝ≥0) :
    ProbabilityMeasure ℝ :=
  match size with
  | some n => finiteTransferProb hH n t
  | none => transferLaw hH h0 hq t t.property

theorem observedTransfer_symmetric (hH : qᴴ=q) (h0 : q≠0) (hq : trace q=0) (size : Option ℕ) (t : ℝ≥0) :
    (observedTransfer hH h0 hq size t : Measure ℝ).map Neg.neg = observedTransfer hH h0 hq size t := by
  cases size with
  | some n => exact finiteTransferLaw_symmetric hH n t
  | none => exact transferLaw_symmetric hH h0 hq t t.property

end Kpz.Experiment
namespace Kpz.Main

open Kpz.CurrentBound Kpz.Setting
open Kpz.Experiment Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The weak-wall response is precisely the variance of the two-measurement law.
The thermodynamic limit is taken at fixed bias before differentiation. -/
theorem measured_transport (hH : qᴴ=q) (h0 : q≠0) (hq : trace q=0) (t : ℝ≥0) :
    let ν := transferLaw hH h0 hq t t.property
    (∀ μ : ℝ, Tendsto (fun n => wallTraceTransfer q n t μ) atTop (𝓝 (wallTransfer q t μ))) ∧
    Tendsto (fun n => finiteTransferProb hH n t) atTop (𝓝 ν) ∧
    HasDerivAt (wallTransfer q t) (ProbabilityTheory.variance (fun j : ℝ => j) (ν : Measure ℝ)) 0 ∧
    ProbabilityTheory.variance (fun j : ℝ => j) (ν : Measure ℝ) =
      chi q*(∑' x : ℤ, |(x:ℝ)| * ct q t x) := by
  obtain ⟨hlim,_,hder⟩ := weak_domain_wall_finite_trace hH h0 hq (t:ℝ)
  have hv := transferLaw_variance hH h0 hq (t:ℝ) t.property
  exact ⟨hlim,finiteTransfer_tendsto hH h0 hq t t.property,hv.symm ▸ hder,hv⟩

/-- The measured variance and the derivative of the weak wall both have exponent 2/3. -/
theorem measured_transport_exponent (hd : 2 ≤ d) (hH : qᴴ=q) (h0 : q≠0) (hq : trace q=0) :
    Tendsto (fun t : ℝ => log (deriv (wallTransfer q t) 0) / log t) atTop (𝓝 ((2:ℝ)/3)) ∧
    Tendsto (fun t : ℝ≥0 => log (ProbabilityTheory.variance (fun j : ℝ => j)
      (transferLaw hH h0 hq t t.property : Measure ℝ)) / log t) atTop (𝓝 ((2:ℝ)/3)) := by
  obtain ⟨a,C,t₀,ha,H⟩ := weak_domain_wall_bounds hd
  have hl : Tendsto (fun t : ℝ => log (deriv (wallTransfer q t) 0)/log t) atTop (𝓝 ((2:ℝ)/3)) := by
    apply log_power_limit (a:=chi q*a) (b:=chi q*C) (A:=C) (B:=C) (mul_pos (chi_pos hH h0) ha)
    filter_upwards [eventually_ge_atTop t₀] with t ht
    simpa only [mul_assoc] using H q hH h0 hq t ht
  refine ⟨hl,?_⟩
  have hcoe : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  exact (hl.comp hcoe).congr fun t => by
    change log (deriv (wallTransfer q (t:ℝ)) 0)/_ = _
    rw [((measured_transport hH h0 hq t).2.2.1).deriv]

/-- Finite and infinite chain transfer records retain a reflection center in every
weak limit after arbitrary deterministic rescaling and recentering. -/
theorem rescaled_measurement_limit (hH : qᴴ=q) (h0 : q≠0) (hq : trace q=0)
    (size : ℕ → Option ℕ) (t : ℕ → ℝ≥0) (scale center : ℕ → ℝ) {ν : ProbabilityMeasure ℝ}
    (h : Tendsto (fun n => (observedTransfer hH h0 hq (size n) (t n)).map
      (fun x => (x-center n)/scale n)) atTop (𝓝 ν)) : ∃ c : ℝ, SymmetricAbout ν c :=
  transfer_rescaling_limit (fun n => observedTransfer_symmetric hH h0 hq (size n) (t n)) scale center h

/-- The distributional input needed for the named exclusions is explicit: it is a pair
of one-sided tail estimates on the candidate law. -/
theorem measured_transfer_excludes_tails (hH : qᴴ=q) (h0 : q≠0) (hq : trace q=0)
    (size : ℕ → Option ℕ) (t : ℕ → ℝ≥0) (scale center : ℕ → ℝ)
    (ν : ProbabilityMeasure ℝ) {k : ℝ} (hk : 0<k)
    (hr : ∀ᶠ x : ℝ in atTop, exp (-x^2) ≤ (ν : Measure ℝ).real (Ioi x))
    (hl : ∀ᶠ x : ℝ in atTop, (ν : Measure ℝ).real (Iic (-x)) ≤ exp (-k*x^3))
    {a : ℝ} (ha : a≠0) (b : ℝ) :
    ¬ Tendsto (fun n => (observedTransfer hH h0 hq (size n) (t n)).map
        (fun x => (x-center n)/scale n)) atTop (𝓝 (ν.map (fun x => a*x+b))) :=
  exclude_affine_limit_of_asymmetric_tails
    (fun n => observedTransfer_symmetric hH h0 hq (size n) (t n)) scale center ν hk hr hl ha b

end Kpz.Main
