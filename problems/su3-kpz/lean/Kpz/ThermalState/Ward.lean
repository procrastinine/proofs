import Kpz.ThermalState.Estimates
import Kpz.ThermalState.SumRule
import Kpz.ThermalState.Coercivity

/-!
# Susceptibility and thermal Ward identities

An invariant nearest-neighbour interaction gives a positive static
susceptibility in every nonzero spin direction. If the ordered-pair
charge passes the two-site Yangian test, its thermal overlap with
the current is the signed average of that susceptibility. The same
constant determines the temperature derivative of the first spatial
moment of the spin correlation.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

variable {v y : Fin N → ℝ} (he : η.h = toCfg h) (hi : Invariant V h)

/-- The zero-field spin susceptibility in the given direction. -/
def susceptibility (η : Bond d) (q : One d) := spatialSum (spinCorrelation η q)

include he hi

theorem susceptibility_limit (v : Fin N → ℝ) (β : ℝ) :
    Tendsto (fluctuation η (V.act v) β) atTop (𝓝 (susceptibility η (V.act v) β)) := by
  obtain ⟨K,ρ,E⟩ := local_estimates he hi v |β|
  exact E.tendsto_fluctuation le_rfl

theorem susceptibility_zero (v : Fin N → ℝ) :
    susceptibility η (V.act v) 0 = (ntr (V.act v * V.act v)).re :=
  spatialSum_zero (local_estimates he hi v)

theorem susceptibility_continuous (v : Fin N → ℝ) :
    Continuous (susceptibility η (V.act v)) :=
  continuous_spatialSum (local_estimates he hi v)

theorem susceptibility_lower (hv : V.act v ≠ 0) (β : ℝ) :
    coercivityConstant η β (V.act v) ≤ susceptibility η (V.act v) β := by
  obtain ⟨K,ρ,E⟩ := local_estimates he hi v |β|
  exact E.coercive hv le_rfl

theorem susceptibility_pos (hv : V.act v ≠ 0) (β : ℝ) :
    0 < susceptibility η (V.act v) β :=
  spatialSum_pos (local_estimates he hi v) hv β

theorem mean_susceptibility_pos (hv : V.act v ≠ 0) (β : ℝ) :
    0 < meanSusceptibility (susceptibility η (V.act v)) β :=
  spatialSum_mean_pos (local_estimates he hi v) hv β

variable (hy : y ≠ 0) (ht : Test V h σ (V.act y))
include hy ht

/-- The equilibrium first moment of the two-point function. The
coefficient is two in the rational normalization. -/
theorem static_sum_rule (v : Fin N → ℝ) (β : ℝ) :
    crossingMoment (spinCorrelation η (V.act v)) β =
      -σ / G.Cadj * ∫ t in (0:ℝ)..β, susceptibility η (V.act v) t := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  have hh := B.coeff_pos
  have hq := B.qpos
  exact crossingMoment_eq he hi hy ht v β (local_estimates he hi v)
    (B := B.q * (B.coeff * ‖V.act v‖^2)) (by positivity) B.rho_pos.le B.rho_lt
    (fun _ i _ j _ => pair_finite B le_rfl (zeroSpin_act he hi v β) i j)

/-- The temperature derivative of the crossing moment is proportional
to the susceptibility at the same temperature. -/
theorem crossing_derivative (v : Fin N → ℝ) (β : ℝ) :
    HasDerivAt (crossingMoment (spinCorrelation η (V.act v)))
      (-σ / G.Cadj * susceptibility η (V.act v) β) β := by
  have hc := susceptibility_continuous he hi v
  rw [show crossingMoment (spinCorrelation η (V.act v)) =
    fun b => -σ / G.Cadj * ∫ t in (0:ℝ)..b, susceptibility η (V.act v) t from
    funext (static_sum_rule he hi hy ht v)]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul _

/-- Free endpoints may move outward together with the ordered charge. -/
theorem free_overlap (v : Fin N → ℝ) (β : ℝ) :
    Tendsto (chainOverlap V η v β) atTop
      (𝓝 ((σ:ℂ) * meanSusceptibility (susceptibility η (V.act v)) β)) :=
  tendsto_chain_overlap he hi hy ht v β (local_estimates he hi v)

/-- A nonzero endpoint coefficient rules out any exceptional finite
temperature for a nearest-neighbour interaction. -/
theorem free_overlap_nonzero (hσ : σ ≠ 0) (hv : V.act v ≠ 0) (β : ℝ) :
    ∃ a : ℝ, 0 < σ * a ∧ a ≠ 0 ∧ Tendsto (chainOverlap V η v β) atTop (𝓝 (a:ℂ)) :=
  tendsto_chain_overlap_nonzero he hi hy ht hσ hv β (local_estimates he hi v)

end Kpz.ThermalState
