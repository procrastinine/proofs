module

public import Mbl.Transport.Kernel
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential regularization and spectral windows

A finite positive measure represents the connected density
correlation. No normalization and no finite second moment are
required. The spectral measure of its derivative has weight ω².
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace Mbl.Transport

open Mbl.LateTime

def flow (μ : Measure ℝ) (t : ℝ) := ∫ ω, displacement ω t ∂μ

def response (μ : Measure ℝ) (η : ℝ) := ∫ ω, currentKernel η ω ∂μ

def currentMass (μ : Measure ℝ) (v : ℝ) := ∫ ω in Set.Icc (-v) v, ω^2 ∂μ

def waveMass (μ : Measure ℝ) (v : ℝ) := μ.real {ω | v < |ω|}

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {η T B : ℝ}

omit [IsFiniteMeasure μ] in
lemma flow_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ flow μ t :=
  integral_nonneg (fun ω => displacement_nonneg ω t)

omit [IsFiniteMeasure μ] in
lemma response_nonneg (μ : Measure ℝ) (hη : 0 ≤ η) : 0 ≤ response μ η :=
  integral_nonneg (currentKernel_nonneg hη)

lemma currentKernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hη : 0 < η) :
    Integrable (currentKernel η) μ := by
  have hc : Continuous (currentKernel η) := by
    unfold currentKernel
    fun_prop (disch := intro ω; positivity)
  exact (integrable_const η).mono_nonneg hc.aestronglyMeasurable
    (Eventually.of_forall (currentKernel_nonneg hη.le))
    (Eventually.of_forall (currentKernel_bound hη))

lemma displacement_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun ω => displacement ω t) μ := by
  have hc : Continuous (fun ω => displacement ω t) :=
    displacement_continuous.comp (continuous_id.prodMk continuous_const)
  exact (integrable_const 4).mono_nonneg hc.aestronglyMeasurable
    (Eventually.of_forall (fun ω => displacement_nonneg ω t))
    (Eventually.of_forall (fun ω => displacement_le ω t))

lemma displacement_on_window (μ : Measure ℝ) [IsFiniteMeasure μ] (T : ℝ) :
    Integrable (Function.uncurry displacement) (μ.prod (volume.restrict (Set.Ioc 0 T))) := by
  exact (integrable_const 4).mono_nonneg displacement_continuous.aestronglyMeasurable
    (Eventually.of_forall (fun x => displacement_nonneg x.1 x.2))
    (Eventually.of_forall (fun x => displacement_le x.1 x.2))

lemma flow_interval (μ : Measure ℝ) [IsFiniteMeasure μ] (hT : 0 < T) :
    IntervalIntegrable (flow μ) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
    (displacement_on_window μ T).integral_prod_right

lemma mean_displacement_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hT : 0 < T) :
    Integrable (fun ω => mean (displacement ω) T) μ := by
  simp only [mean, smul_eq_mul, intervalIntegral.integral_of_le hT.le]
  exact (displacement_on_window μ T).integral_prod_left.const_mul _

lemma mean_flow (μ : Measure ℝ) [IsFiniteMeasure μ] (hT : 0 < T) :
    (∫ ω, mean (displacement ω) T ∂μ) = mean (flow μ) T := by
  simp only [mean, smul_eq_mul, intervalIntegral.integral_of_le hT.le]
  rw [integral_const_mul, integral_integral_swap (displacement_on_window μ T)]
  rfl

/-- Only positive averages of the squared density change enter. -/
theorem response_le (μ : Measure ℝ) [IsFiniteMeasure μ] (hη : 0 < η) :
    response μ η ≤ η * (flow μ η⁻¹ + mean (flow μ) η⁻¹) := by
  have ht := inv_pos.mpr hη
  have h₁ := displacement_integrable μ η⁻¹
  have h₂ := mean_displacement_integrable μ ht
  refine (integral_mono (currentKernel_integrable μ hη) ((h₁.add h₂).const_mul η)
    (currentKernel_le hη)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add h₁ h₂, mean_flow μ ht]
  rfl

theorem response_of_flow (hη : 0 < η)
    (h : ∀ t ∈ Set.Icc 0 η⁻¹, flow μ t ≤ B) :
    response μ η ≤ 2 * η * B := by
  have ht := inv_pos.mpr hη
  have hh : mean (flow μ) η⁻¹ ≤ B := by
    have hw := intervalIntegral.integral_mono_on ht.le (flow_interval μ ht)
      (intervalIntegrable_const (c := B)) h
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hw
    rw [mean, smul_eq_mul, inv_mul_le_iff₀ ht]
    exact hw
  apply (response_le μ hη).trans
  rw [show 2 * η * B = η * (B+B) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add (h _ ⟨ht.le,le_rfl⟩) hh) hη.le

lemma currentKernel_low (hη : 0 < η) {ω : ℝ} (hω : ω ∈ Set.Icc (-η) η) :
    ω^2 ≤ 2*η * currentKernel η ω := by
  have hh : ω^2 ≤ η^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ω) (abs_le.mpr hω) 2
  rw [currentKernel, ← mul_assoc, ← mul_div_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  rw [one_le_div (by positivity)]
  linarith

lemma currentKernel_high (hη : 0 < η) {ω : ℝ} (hω : η ≤ |ω|) :
    η ≤ 2 * currentKernel η ω := by
  have hh : η^2 ≤ ω^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hη.le hω 2
  rw [currentKernel, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hh hη.le]

theorem currentMass_le (μ : Measure ℝ) [IsFiniteMeasure μ] (hη : 0 < η) :
    currentMass μ η ≤ 2*η * response μ η := by
  have hg := (currentKernel_integrable μ hη).const_mul (2*η)
  have hf : IntegrableOn (fun ω : ℝ => ω^2) (Set.Icc (-η) η) μ :=
    (continuous_id.pow 2).integrableOn_Icc
  rw [response, ← integral_const_mul]
  apply (setIntegral_mono_on hf hg.integrableOn measurableSet_Icc
    (fun _ hω => currentKernel_low hη hω)).trans
  exact setIntegral_le_integral hg (Eventually.of_forall (fun ω =>
    mul_nonneg (by positivity) (currentKernel_nonneg hη.le ω)))

theorem waveMass_le (μ : Measure ℝ) [IsFiniteMeasure μ] (hη : 0 < η) :
    η * waveMass μ η ≤ 2 * response μ η := by
  have hg := (currentKernel_integrable μ hη).const_mul 2
  have hm : MeasurableSet {ω : ℝ | η < |ω|} := measurableSet_lt measurable_const
    continuous_abs.measurable
  rw [waveMass, mul_comm, ← smul_eq_mul, ← setIntegral_const, response, ← integral_const_mul]
  apply (setIntegral_mono_on (integrable_const η).integrableOn hg.integrableOn hm
    (fun _ hω => currentKernel_high hη (le_of_lt hω))).trans
  exact setIntegral_le_integral hg (Eventually.of_forall (fun ω =>
    mul_nonneg (by norm_num) (currentKernel_nonneg hη.le ω)))

end Mbl.Transport
