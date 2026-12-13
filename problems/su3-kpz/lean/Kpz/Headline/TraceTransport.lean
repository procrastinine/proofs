import Kpz.Headline.TraceTangent
import Kpz.Headline.TraceRows

/-!
# A common probability packet for finite-scale spectral products

The conditional row law is evaluated at the inverse tangent of the
rescaled momentum. Weighting its fixed momentum marginal now reproduces
the physical cut exactly, including the Jacobian.
-/

noncomputable section

open Real Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped Topology ENNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Transport Kpz.LaxFamily

variable {Ω : Type*} [MeasurableSpace Ω] (κ : Kernel ℝ Ω) [IsMarkovKernel κ]

def liftChart (N : ℝ) (p : ℝ × Ω) := (chart N p.1,p.2)

lemma liftChart_measurable (N : ℝ) :
    Measurable (liftChart (Ω := Ω) N) :=
  ((chart_measurable N).comp measurable_fst).prodMk measurable_snd

def chartKernel (N : ℝ) : Kernel ℝ Ω := κ.comap (chart N) (chart_measurable N)

instance (N : ℝ) : IsMarkovKernel (chartKernel κ N) := by unfold chartKernel; infer_instance

lemma transported {N : ℝ} (hn : 0 < N) :
    (momentumMeasure ⊗ₘ chartKernel κ N).map (liftChart N) =
      (brillouin ⊗ₘ κ).withDensity (fun z => density N z.1) := by
  have hc : momentumMeasure.map (chart N) = brillouin.withDensity (density N) := chart_measure hn
  rw [← Measure.withDensity_compProd (density_measurable N),← hc]
  ext s hs
  rw [Measure.map_apply (liftChart_measurable _) hs,
    Measure.compProd_apply ((liftChart_measurable _) hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (chart_measurable _)]
  rfl

lemma chart_integral {N : ℝ} (hn : 0 < N) {f : ℝ × Ω → ℝ} (hf : Measurable f) :
    (∫ p, f (liftChart N p) ∂momentumMeasure ⊗ₘ chartKernel κ N) =
      ∫ p, f p/Dk p.1^2/N^2 ∂brillouin ⊗ₘ κ := by
  have hm : Measurable (fun z : ℝ × Ω => density N z.1) :=
    (density_measurable N).comp measurable_fst
  rw [← integral_map (liftChart_measurable N).aemeasurable hf.aestronglyMeasurable,
    transported κ hn,integral_withDensity_eq_integral_toReal_smul hm (by simp [density])]
  apply integral_congr_ae
  exact .of_forall fun p => by
    dsimp only
    rw [density,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    ring

lemma chart_integrable {N : ℝ} (hn : 0 < N) {f : ℝ × Ω → ℝ} (hf : Measurable f) :
    Integrable (fun p => f (liftChart N p)) (momentumMeasure ⊗ₘ chartKernel κ N) ↔
      Integrable (fun p => f p/Dk p.1^2/N^2) (brillouin ⊗ₘ κ) := by
  have hm : Measurable (fun z : ℝ × Ω => density N z.1) :=
    (density_measurable N).comp measurable_fst
  change Integrable (f ∘ liftChart N) _ ↔ _
  rw [← integrable_map_measure hf.aestronglyMeasurable (liftChart_measurable _).aemeasurable,
    transported κ hn,integrable_withDensity_iff_integrable_smul' hm (by simp [density])]
  have he (p : ℝ × Ω) : (density N p.1).toReal * f p = f p/Dk p.1^2/N^2 := by
    rw [density,ENNReal.toReal_ofReal (by positivity)]
    ring
  simp only [smul_eq_mul,he]

end Kpz.Headline.Static
