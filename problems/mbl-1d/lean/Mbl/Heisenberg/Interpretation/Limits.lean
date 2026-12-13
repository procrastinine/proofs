module

public import Mbl.Heisenberg.Interpretation.WallLaw
public import Mbl.Heisenberg.Interpretation.Displacement
public import Mbl.Heisenberg.Interpretation.Centering

/-!
# Thermodynamic limits for the three measurements

The limits entering Theorem 1.1 exist at every disorder strength.
Polarization has total mass one. The domain-wall measurement converges
uniformly over events. The thermal limit commutes with the integral
over any fixed time window.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime MeasureTheory Filter
open scoped Topology ENNReal Matrix.Norms.L2Operator

open Mbl.Counting

/-- The bound for wall transfers as a statement about probability measures. -/
theorem WallControl.probabilities {W ζ : ℝ} (h : WallControl W ζ) (x : ℤ) :
    ∃ K : (ℤ → ℝ) → ℝ, ExpMoment K ∧
      ∀ᵐ ω ∂disorder, ∀ t u : ℝ, 0 ≤ u →
        let event := {n : ℕ | K ω * (1+|t|)^ζ + u ≤ (n:ℝ)}
        (∀ c d : ℤ, c ≤ x → x+1 ≤ d →
          (wallLaw (Icc c d) W ω x t).real event ≤ Real.exp (-u)) ∧
        (lineWallLaw W ω x t).real event ≤ Real.exp (-u) := by
  obtain ⟨K,hK,hω⟩ := h x
  refine ⟨K,hK,?_⟩
  filter_upwards [hω] with ω he
  intro t u hu
  dsimp only
  obtain ⟨hf,hl⟩ := he t u hu
  constructor
  · intro c d hc hd
    rw [← wallTail_eq_measure]
    exact hf c d hc hd
  · rw [← lineWallTail_eq_measure]
    exact hl

/-- Convergence and normalization of the measurements, independently of
the strong-disorder estimates for their time dependence. The Gibbs
limits hold on a single set of full measure for every finite β. -/
theorem physical_limits (W : ℝ) :
    (∀ t : ℝ, HasSum (fun r => spinProfile W r t) 1 ∧
      Tendsto (fun Λ => ∫ ω, displacement Λ W ω t ∂disorder) atTop (𝓝 (secondMoment W t)) ∧
      ∀ r : ℤ, Integrable (fun ω => lineCorr W ω 0 r t) disorder ∧
        Tendsto (fun Λ => ∫ ω, normalizedTrace ((1 + Z Λ 0) * orbit (H Λ W ω) (Z Λ r) t)
          ∂disorder) atTop (𝓝 (spinProfile W r t))) ∧
    (∀ ω x t, IsProbabilityMeasure (lineWallLaw W ω x t) ∧
      TendstoUniformly (fun Λ => (wallLaw Λ W ω x t).real) (lineWallLaw W ω x t).real atTop) ∧
    (∀ᵐ ω ∂disorder, ∀ β : ℝ,
      Tendsto (fun Λ => Thermal.gibbs (H Λ W ω) β (Z Λ 0)) atTop (𝓝 (spinMean W ω β : ℂ)) ∧
      TendstoLocallyUniformly (fun Λ => Thermal.finite Λ W ω β) (thermalCorr W ω β) atTop ∧
      Continuous (thermalCorr W ω β) ∧
      ∀ T : ℝ, 0 < T →
        IntervalIntegrable (fun t => 2 * (T-t)/T^2 * thermalCorr W ω β t) volume 0 T ∧
        Tendsto (fun Λ => triangular (Thermal.finite Λ W ω β) T) atTop
          (𝓝 (triangular (thermalCorr W ω β) T)) ∧
        triangular (thermalCorr W ω β) T ∈ Set.Icc (0:ℝ) 1) := by
  refine ⟨fun t => ⟨spinProfile_sum W t,displacement_limit W t,
    fun r => ⟨integrable_lineCorr _ _ _ _,spinProfile_limit W r t⟩⟩,
    fun ω x t => ⟨inferInstance,lineWallLaw_limit W ω x t⟩,?_⟩
  filter_upwards [fields_bounded] with ω hω
  intro β
  exact ⟨spinMean_gibbs W β zero_le_one hω,thermalCorr_uniform W β zero_le_one hω,
    thermalCorr_continuous W β zero_le_one hω,fun T hT =>
      ⟨thermal_memory_integrable W β zero_le_one hω T,
       thermal_memory_limit W β zero_le_one hω T,thermal_memory_unit W β zero_le_one hω hT⟩⟩

end Mbl.Heisenberg
