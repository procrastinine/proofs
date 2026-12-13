module

public import Quench.Thermal.Resolution

/-!
# Recovering the spatial transfer measure

Multiplying by exp(−h) makes the measure finite. Its characteristic
function is the spatial pair evaluated at complex separation with
real part one. Angular data on a single open period therefore suffice
for uniqueness, even if the unweighted measure has infinite mass.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Complex
open scoped ENNReal ComplexConjugate

def transferPoint (p : Transfer) : Lab := (p.1,p.2)
def transferWeight (p : Transfer) := ENNReal.ofReal (transferHeat 1 p)

def transferTilt (τ : Measure Transfer) :=
  (τ.withDensity transferWeight).map transferPoint

variable {τ ρ : Measure Transfer} {b c : ℝ}

theorem transferPoint_embedding : MeasurableEmbedding transferPoint := by
  refine Measurable.measurableEmbedding (by unfold transferPoint;fun_prop) ?_
  intro p q he
  exact Prod.ext (NNReal.eq (congrArg Prod.fst he)) (Int.cast_injective (α := ℝ)
    (congrArg Prod.snd he))

theorem transferWeight_measurable : Measurable transferWeight := by
  unfold transferWeight transferHeat decay
  fun_prop

theorem transferTilt_injective : Function.Injective transferTilt := by
  intro τ ρ he
  have hz (p : Transfer) : transferWeight p ≠ 0 := (ENNReal.ofReal_pos.mpr (decay_pos _ _)).ne'
  have hf (p : Transfer) : transferWeight p ≠ ∞ := ENNReal.ofReal_ne_top
  simpa only [withDensity_inv_same transferWeight_measurable (ae_of_all _ hz)
    (ae_of_all _ hf)] using congrArg (fun ν : Measure Transfer =>
      ν.withDensity (fun p => (transferWeight p)⁻¹)) (transferPoint_embedding.map_injective he)

theorem TransferGrowth.tilt_finite (h : TransferGrowth τ b) :
    IsFiniteMeasure (transferTilt τ) := by
  have : IsFiniteMeasure (τ.withDensity transferWeight) :=
    isFiniteMeasure_withDensity_ofReal (h.integrable _ one_pos).hasFiniteIntegral
  unfold transferTilt
  infer_instance

theorem transferTilt_transform (τ : Measure Transfer) (r t : ℝ) :
    jointFourier (transferTilt τ) r t = spatial τ t (1 - r*I) := by
  rw [jointFourier,transferTilt,integral_map transferPoint_embedding.measurable.aemeasurable
    (by fun_prop),integral_withDensity_eq_integral_toReal_smul transferWeight_measurable
      (ae_of_all τ (fun _ => ENNReal.ofReal_lt_top)),spatial]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [transferWeight,transferHeat,ENNReal.toReal_ofReal (decay_pos _ _).le,real_smul,
    decay,ofReal_exp,← Complex.exp_add,transferWave]
  unfold transferPoint
  push_cast
  congr 1
  ring

theorem spatial_periodic (τ : Measure Transfer) (z : ℂ) :
    Function.Periodic (fun θ => spatial τ θ z) (2*π) :=
  fun θ => integral_congr_ae (ae_of_all _ (transferWave_period θ z))

theorem TransferGrowth.ext (h : TransferGrowth τ b) (g : TransferGrowth ρ c)
    (he : ∀ θ ∈ Ioo 0 (2*π), ∀ r : ℝ, 0 < r → spatial τ θ r = spatial ρ θ r) :
    τ = ρ := by
  have : IsFiniteMeasure (transferTilt τ) := h.tilt_finite
  have : IsFiniteMeasure (transferTilt ρ) := g.tilt_finite
  apply transferTilt_injective
  apply jointFourier_ext
  intro u θ
  rw [transferTilt_transform,transferTilt_transform]
  refine analytic_eq_right (fun z hz => h.analytic θ hz) (fun z hz => g.analytic θ hz)
    (fun r hr => ?_) _ (by simp)
  have ha : EqOn (fun θ => spatial τ θ r) (fun θ => spatial ρ θ r) (Ioo 0 (2*π)) :=
    fun t ht => he t ht r hr
  have hc := ha.closure (h.spatial_continuous hr) (g.spatial_continuous hr)
  rw [closure_Ioo (by positivity : (0:ℝ) ≠ 2*π)] at hc
  obtain ⟨n,hn,-⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : (0:ℝ) < 2*π) θ 0
  rw [zero_add] at hn
  exact ((spatial_periodic τ r).sub_zsmul_eq n).symm.trans
    ((hc ⟨hn.1,hn.2.le⟩).trans ((spatial_periodic ρ r).sub_zsmul_eq n))

def reverseLevel (p : Transfer) : Transfer := (p.1,-p.2)

theorem reverseLevel_measurable : Measurable reverseLevel := by
  unfold reverseLevel
  fun_prop

theorem TransferGrowth.reverse (h : TransferGrowth τ b) :
    TransferGrowth (τ.map reverseLevel) b := by
  obtain ⟨C,hC,hb⟩ := h.near
  have hm (r : ℝ) : Measurable (transferHeat r) := by unfold transferHeat decay;fun_prop
  refine ⟨fun r hr => (integrable_map_measure (hm r).aestronglyMeasurable
    reverseLevel_measurable.aemeasurable).mpr (h.integrable _ hr),C,hC,fun r hr hr' => ?_⟩
  rw [integral_map reverseLevel_measurable.aemeasurable (hm r).aestronglyMeasurable]
  exact hb r hr hr'

theorem spatial_reverse (τ : Measure Transfer) (θ r : ℝ) :
    spatial (τ.map reverseLevel) θ r = conj (spatial τ θ r) := by
  rw [spatial,spatial,integral_map reverseLevel_measurable.aemeasurable
    (transferWave_measurable _ _).aestronglyMeasurable,← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp [transferWave,reverseLevel,← exp_conj]

theorem TransferGrowth.symmetric (h : TransferGrowth τ b) {C : ℝ → ℝ → ℝ}
    (he : Represents (spatial τ) C) : τ.map reverseLevel = τ := by
  refine h.reverse.ext h (fun θ hθ r hr => ?_)
  rw [spatial_reverse,he θ hθ r hr,conj_ofReal]

theorem reverseLevel_singleton (p : Transfer) : reverseLevel ⁻¹' {p} = {reverseLevel p} := by
  have hr : Function.Involutive reverseLevel := fun q => by simp [reverseLevel]
  ext q
  exact hr.eq_iff


end Quench.Thermal
end
