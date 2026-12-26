import Kpz.ThermalOrder.BulkDerivative

/-!
# Field susceptibility at the end of the chain

For commuting directions the derivative of the end mean is the average
of the bulk susceptibility along the temperature interval. A uniform
clustering estimate supplies an integrable bound for differentiation
under this integral.
-/

noncomputable section

open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two Invariant Test)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalOrder

variable {d n : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ p q : One d}

namespace Boundary

theorem bulk_interval (hψ : Admissible η ψ) (β : ℝ) (q : One d) :
    IntegrableOn (fun v => bulkMean η (v*β) ψ q) (Set.Ioc (0:ℝ) 1) := by
  have hm : Measurable (fun v => bulkMean η (v*β) ψ q) :=
    measurable_of_tendsto_metrizable (f:=middlePath η β ψ q)
      (fun n => (continuous_middle hψ q n).measurable)
      (tendsto_pi_nhds.mpr fun v => mid_limit (β:=v*β) hψ q)
  refine (integrable_const ‖q‖).mono' hm.aestronglyMeasurable (Eventually.of_forall fun v =>
    le_of_tendsto (mid_limit (β:=v*β) hψ q).norm (Eventually.of_forall fun n => ?_))
  exact (norm_gibbs_le _ _ 1 (hψ.exponent _ n)).trans (Kpz.Experiment.norm_loc_op_le _ q)

theorem integrated_derivative (hψ : Admissible η ψ) (hp : Admissible η p) (hc : Commute p ψ)
    (hq : qᴴ = q) (β : ℝ) :
    IntegrableOn (fun v => chi hψ (v*β) q p) (Set.Ioc (0:ℝ) 1) ∧
    HasDerivAt (fun t => (∫ v in (0:ℝ)..1, bulkMean η (v*β) (vary ψ p t) q).re)
      (∫ v in (0:ℝ)..1, chi hψ (v*β) q p) 0 := by
  let M : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)
  let F := fun t v : ℝ => (bulkMean η (v*β) (vary ψ p t) q).re
  let D := fun t v : ℝ => chi (vary_admissible hψ hp t) (v*β) q p
  obtain ⟨C,hC⟩ := chi_bound η β q hq hp
  have hi (t : ℝ) : Integrable (F t) M := (bulk_interval (vary_admissible hψ hp t) β q).re
  have hm : Measurable (D 0) :=
    (chi_measurable (vary_admissible hψ hp 0) hp (vary_commute hc (.refl p) 0) hq).comp
      (measurable_id.mul_const _)
  have hb : ∀ᵐ v ∂M, ∀ t ∈ (Set.univ : Set ℝ), ‖D t v‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ:=MeasureTheory.volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with v hv t _
    apply hC _ (vary_commute hc (.refl p) t)
    rw [abs_mul,abs_of_pos hv.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hv.2
  have hd : ∀ᵐ v ∂M, ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (fun u => F u v) (D t v) t := by
    refine Eventually.of_forall fun v t _ => ?_
    have ht := vary_admissible hψ hp t
    exact bulk_derivative hψ hp hc hq (GibbsLimit.polar η (v*β) ht.conserved ht.herm)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (x₀:=(0:ℝ)) (bound:=fun _ => C) univ_mem
    (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi 0)
    hm.aestronglyMeasurable hb (integrable_const C) hd
  have hr (t : ℝ) : ∫ v, F t v ∂M =
      (∫ v in (0:ℝ)..1, bulkMean η (v*β) (vary ψ p t) q).re := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_re (bulk_interval (vary_admissible hψ hp t) β q)
  simp_rw [hr] at h
  simp only [D,vary_zero] at h
  rw [intervalIntegral.integral_of_le zero_le_one (f:=fun v => chi hψ (v*β) q p)]
  exact h

variable {σ : ℝ}

/-- Both thermodynamic identities for a family of fields that preserves
the bond commutator of the ordered operator. -/
theorem end_response (hψ : Admissible η ψ) (hp : Admissible η p) (hc : Commute p ψ)
    (hq : qᴴ = q) (hψq : Commute q ψ) (hpq : Commute q p) (hσ : σ ≠ 0)
    (hZ : ∀ t, Telescopes η (vary ψ p t) q σ) (β : ℝ) :
    endMean η β ψ q = ∫ v in (0:ℝ)..1, bulkMean η (v*β) ψ q ∧
    HasDerivAt (fun t => (endMean η β (vary ψ p t) q).re)
      (∫ v in (0:ℝ)..1, chi hψ (v*β) q p) 0 := by
  have he (t : ℝ) := end_mean (β:=β) (vary_admissible hψ hp t)
    (vary_commute hψq hpq t) hσ (hZ t)
  refine ⟨by simpa only [vary_zero] using he 0,?_⟩
  simp_rw [he]
  exact (integrated_derivative hψ hp hc hq β).2

end Boundary

end Kpz.ThermalOrder
