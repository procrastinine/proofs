module

public import Quench.Thermal.Limit

/-!
# A criterion independent of the choice of positive susceptibility scale
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal

open MeasureTheory

variable {a : ℝ} {A : ℕ → ℝ} {μ : ℕ → FiniteMeasure ℝ} {f : ℝ → ℝ}

/-- Divide the spectral measure by the same positive scale used for the
equilibrium and real-time experiments. -/
def inUnits (a : ℝ) (μ : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  ⟨ENNReal.ofReal a⁻¹ • (μ : Measure ℝ),
    (μ : Measure ℝ).smul_finite ENNReal.ofReal_ne_top⟩

theorem inUnits_integral (ha : 0 < a) (σ : FiniteMeasure ℝ) (g : ℝ → ℝ) :
    (∫ y, g y ∂(inUnits a σ : Measure ℝ)) = (∫ y, g y ∂(σ : Measure ℝ)) / a := by
  change (∫ y, g y ∂(ENNReal.ofReal a⁻¹ • (σ : Measure ℝ))) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,div_eq_inv_mul]

theorem inUnits_reading (ha : 0 < a) (σ : FiniteMeasure ℝ) (m : ℕ) :
    reading (inUnits a σ) m = reading σ m / a :=
  inUnits_integral ha σ (kernel m)

theorem inUnits_cosine (ha : 0 < a) (σ : FiniteMeasure ℝ) (t : ℝ) :
    cosine (inUnits a σ) t = cosine σ t / a :=
  inUnits_integral ha σ (fun E => Real.cos (E*t))

/-- At a fixed or moving spatial momentum, a single sequence of
normalizations suffices. No high-frequency bound on its own is needed. -/
theorem scaled_criterion (ha : ∀ᶠ i in atTop, 0 < A i) (hf : Trace f) :
    (∀ m : ℕ, Tendsto (fun i => reading (μ i) m / A i) atTop (𝓝 (harmonic f m))) ↔
      LocallyUniform (fun i t => cosine (μ i) t / A i) f := by
  let ν i := inUnits (A i) (μ i)
  refine Iff.trans (b := HarmonicLimit ν f) ?_ ?_
  · exact forall_congr' fun m => tendsto_congr'
      (ha.mono fun i hi => (inUnits_reading hi (μ i) m).symm)
  rw [harmonic_limit_iff hf,locallyUniform_iff hf.continuous,locallyUniform_iff hf.continuous]
  exact forall_congr' fun x => forall_congr' fun t => forall_congr' fun _ =>
    tendsto_congr' (ha.mono fun i hi => inUnits_cosine hi (μ i) (x i))

theorem scaled_moving (ha : ∀ᶠ i in atTop, 0 < A i) (hf : Trace f)
    (h : ∀ m : ℕ, Tendsto (fun i => reading (μ i) m / A i) atTop (𝓝 (harmonic f m)))
    {s : ℕ → ℝ} {t : ℝ} (ht : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun i => cosine (μ i) (s i) / A i) atTop (𝓝 (f t)) :=
  (locallyUniform_iff hf.continuous).mp ((scaled_criterion ha hf).mp h) s t ht

end Quench.Thermal
end
