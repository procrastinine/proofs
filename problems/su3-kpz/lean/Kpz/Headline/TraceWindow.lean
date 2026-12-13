module

public import Kpz.Headline.TraceProjection
public import Kpz.Headline.TraceShells
public import Kpz.Profile.WaveMomentumPacket
public import Kpz.Profile.WaveMomentumTent

/-!
# From a common probability limit to the infinite momentum measure

Dividing away the packet density gives a sigma-finite measure with exact
momentum marginal. Convergence holds for any integrable momentum weight,
including a sharp window away from zero.
-/

@[expose] public section
noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Headline.Static.Views

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : ℝ → Measure Y} {p : Y → ℝ} {u : ℝ → Y → I → ℂ} {m : ℕ} {l H : ℝ}

namespace Cluster

variable (C : Cluster μ p packetMeasure u)

def ν : Measure (Views I) :=
  (C.law : Measure (Views I)).withDensity (fun y => cutWeight (momentum y))

instance : SigmaFinite C.ν := by
  unfold ν cutWeight
  infer_instance

lemma distribution : C.ν.map momentum = momentumMeasure := by
  rw [ν,map_density _ momentum_measurable cutWeight_measurable,C.marginal,packet_unweight]

lemma nonzero : ∀ᵐ y ∂C.ν, momentum y ≠ 0 := by
  unfold ν
  apply Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have h := packet_ae_ne
  rw [← C.marginal] at h
  exact ae_of_ae_map momentum_measurable.aemeasurable h

lemma cost :
    (∫ y, ‖1-phase (-momentum y)‖^2 ∂C.ν) = 1 := by
  have h := (chord_mass (-1)).2
  have hi := (chord_mass (-1)).1
  rw [← C.distribution] at h hi
  rw [integral_map momentum_measurable.aemeasurable hi.aestronglyMeasurable] at h
  simpa using h

private lemma unweight (ρ₀ : Measure X) {r : X → ℝ} (hr : Measurable r) (g : ℝ → ℝ)
    (f : X → ℝ) :
    (∫ x, (cutWeight (r x)).toReal * g (r x) * f x ∂ρ₀) =
      (∫ x, g (r x)*f x ∂ρ₀.withDensity (fun x => cutWeight (r x))) := by
  rw [integral_withDensity_eq_integral_toReal_smul (show Measurable (fun x => cutWeight (r x)) from cutWeight_measurable.comp hr)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,mul_assoc]

theorem cut_integrals (hp : Measurable p) (hρ : ∀ N, (μ N).map p = packetMeasure)
    (hm : ∀ N i, Measurable fun y => u N y i) (hu : ∀ N y i, ‖u N y i‖ = 1)
    (s : Fin m → I) {f : (Fin m → ℂ) → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : Integrable g momentumMeasure) :
    Tendsto (fun N => ∫ y, g (p y) * f (fun j => u N y (s j))
      ∂(μ N).withDensity (fun y => cutWeight (p y))) C.W
      (𝓝 (∫ y, g (momentum y) * f (fun j => value y (s j)) ∂C.ν)) := by
  rw [← packet_unweight,integrable_withDensity_iff_integrable_smul' cutWeight_measurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hg
  simp only [smul_eq_mul] at hg
  have ht := C.integrals hp hρ hm hu s hf hg
  simp only [unweight _ hp,unweight _ momentum_measurable] at ht
  exact ht

lemma integrable_shell (hl : 0 < l) (H : ℝ) :
    Integrable ((shell id l H).indicator (fun _ => (1:ℝ))) momentumMeasure := by
  apply (Window.high_cost hl).1.mono
    ((measurable_const.indicator (shell_measurable measurable_id l H)).aestronglyMeasurable)
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ shell id l H
  · rw [indicator_of_mem hy,Window.high,ite_eq_left (show l < |y| from hy.1)]
    norm_num
  rw [indicator_of_notMem hy,norm_zero]
  exact norm_nonneg _

lemma finite_shell (hl : 0 < l) (H : ℝ) :
    IntegrableOn (fun _ => (1:ℝ)) (shell momentum l H) C.ν := by
  have hi := integrable_shell hl H
  rw [← C.distribution] at hi
  rw [← integrable_indicator_iff (shell_measurable momentum_measurable l H)]
  exact hi.comp_measurable momentum_measurable

private lemma on_shell (ρ₀ : Measure X) {r : X → ℝ} (hr : Measurable r) (f : X → ℝ) :
    (∫ y, (shell id l H).indicator (fun _ => (1:ℝ)) (r y) * f y ∂ρ₀) =
      ∫ y in shell r l H, f y ∂ρ₀ := by
  rw [← integral_indicator (shell_measurable hr _ _)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases h : y ∈ shell r l H
  · rw [indicator_of_mem h,indicator_of_mem (show r y ∈ shell id l H from h),one_mul]
  rw [indicator_of_notMem h,indicator_of_notMem (show r y ∉ shell id l H from h),zero_mul]

theorem windows (hp : Measurable p) (hρ : ∀ N, (μ N).map p = packetMeasure)
    (hm : ∀ N i, Measurable fun y => u N y i) (hu : ∀ N y i, ‖u N y i‖ = 1)
    (s : Fin m → I) {f : (Fin m → ℂ) → ℝ} (hf : Continuous f)
    (hl : 0 < l) (H : ℝ) :
    Tendsto (fun N => ∫ y in shell p l H, f (fun j => u N y (s j))
      ∂(μ N).withDensity (fun y => cutWeight (p y))) C.W
      (𝓝 (∫ y in shell momentum l H, f (fun j => value y (s j)) ∂C.ν)) := by
  have ht := C.cut_integrals hp hρ hm hu s hf (integrable_shell hl H)
  simp only [on_shell _ hp,on_shell _ momentum_measurable] at ht
  exact ht

end Cluster

end Kpz.Headline.Static.Views
