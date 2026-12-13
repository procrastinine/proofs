import Kpz.Profile.ScatterGaugeVectorCost
import Kpz.Profile.JetChord

/-!
# Vector approximation in the joint spectrum

The error of an undamped phase is controlled by the same cost as a
random list. The singular weighted integral exists on the full joint
spectrum, including momenta tending to zero.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N C x t k K : ℝ}
  {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {F : ℝ × Ω → X → ℂ}
  {Z : ℝ × Ω → PhaseState} {μ : Measure PhaseState} [IsProbabilityMeasure μ]

def evolution (Z : ℝ × Ω → PhaseState) (N x t : ℝ) (p : ℝ × Ω) :=
  Angle.unit (chargeAngle N x t p.1 (Z p))

def approximation (Z : ℝ × Ω → PhaseState) (x t : ℝ) (p : ℝ × Ω) :=
  Angle.unit (bandAngle x t (Z p))

def relativeCost (Z : ℝ × Ω → PhaseState) (N x t : ℝ) (p : ℝ × Ω) :=
  errorAngle N x t p.1 (Z p)/Dk p.1^2

lemma evolution_ok (hZ : Measurable Z) (N x t : ℝ) : Unimodular (evolution Z N x t) :=
  ⟨by unfold evolution chargeAngle Angle.unit;fun_prop,fun _ => Angle.norm_unit _⟩

lemma approximation_ok (hZ : Measurable Z) (x t : ℝ) : Unimodular (approximation Z x t) :=
  ⟨by unfold approximation bandAngle Angle.unit;fun_prop,fun _ => Angle.norm_unit _⟩

lemma relativeCost_measurable (hZ : Measurable Z) (N x t : ℝ) :
    Measurable (relativeCost Z N x t) := by
  unfold relativeCost errorAngle chargeAngle bandAngle Dk
  fun_prop

lemma cutDensity_measurable {P Q : ℝ × Ω → ℂ} (hP : Measurable P) (hQ : Measurable Q) :
    Measurable (cutDensity P Q) :=
  ((hP.sub hQ).norm.pow_const 2).div ((Dk_continuous.measurable.comp measurable_fst).pow_const 2)

lemma cutDensity_nonneg (P Q : ℝ × Ω → ℂ) (p : ℝ × Ω) :
    0 ≤ cutDensity P Q p := by unfold cutDensity;positivity

lemma cost_error {p : ℝ × Ω} (hl : 0 ≤ (Z p).2.2.2) (N x t : ℝ) :
    cutDensity (evolution Z N x t) (approximation Z x t) p ≤ 4 * relativeCost Z N x t p := by
  rw [cutDensity,relativeCost,←mul_div_assoc,evolution,approximation,← Angle.chord,Jet.chord_one_sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  unfold errorAngle
  linarith only [(angle_bounds (a := chargeAngle N x t p.1 (Z p)) (b := bandAngle x t (Z p))
    hl).2.2.1]

structure Approximation (κ : Kernel ℝ Ω) (Z : ℝ × Ω → PhaseState) (N x t B : ℝ) : Prop where
  measurable : Measurable Z
  positive : ∀ᵐ p ∂brillouin ⊗ₘ κ, 0 ≤ (Z p).2.2.2
  integrable : Integrable (relativeCost Z N x t) (brillouin ⊗ₘ κ)
  small : (∫ p, relativeCost Z N x t p ∂brillouin ⊗ₘ κ)/N^2 ≤ B

theorem approximation_of_cost (hZ : Measurable Z)
    (hl : ∀ᵐ p ∂brillouin ⊗ₘ κ, 0 ≤ (Z p).2.2.2)
    (hd : 2 ≤ d) (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (hC : 0 < C) (hn : 1 ≤ N) (hε : 0 < ε) (hu : ε ≤ 1) (hlog : 1 ≤ log (2*N))
    (hK : 1 ≤ K) (hK' : K ≤ N^(1/10:ℝ))
    (hs : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) →
      PhaseMoments q C N ε x t k (phaseLaw κ Z k)) :
    Approximation κ Z N x t (vectorBudget C N ε x t K) := by
  have h' := Measure.ae_ae_of_ae_compProd hl
  have hp : ∀ᵐ k ∂brillouin, ∀ᵐ z ∂(phaseLaw κ Z k : Measure PhaseState), 0 ≤ z.2.2.2 := by
    filter_upwards [h'] with p hp
    have hm : Measurable (fun z => Z (p,z)) := hZ.comp measurable_prodMk_left
    rw [phaseLaw_apply,ae_map_iff hm.aemeasurable (by measurability)]
    exact hp
  obtain ⟨hi,hb⟩ := vector_cost hZ hp hd hh h₀ ht hC hn hε hu hlog hK hK' hs
  have he (p) : ∫ z, relativeCost Z N x t (p,z) ∂κ p =
      conditionalError κ Z N x t p / Dk p^2 := by
    simp only [relativeCost,conditionalError_eq hZ,integral_div]
  have hc : Integrable (relativeCost Z N x t) (brillouin ⊗ₘ κ) := by
    refine (Measure.integrable_compProd_iff
      (relativeCost_measurable hZ N x t).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [h'] with p hp'
      have hm : Measurable (fun z => Z (p,z)) := hZ.comp measurable_prodMk_left
      have hi' : Integrable (fun z => errorAngle N x t p (Z (p,z))) (κ p) := by
        refine Integrable.of_bound (by unfold errorAngle chargeAngle bandAngle;fun_prop) 2 ?_
        filter_upwards [hp'] with z hz
        rw [Real.norm_eq_abs]
        exact (damped_pointwise _ hz).1
      exact hi'.div_const (Dk p^2)
    refine hi.congr ?_
    filter_upwards [h'] with p hp'
    rw [←he p]
    refine integral_congr_ae ?_
    filter_upwards [hp'] with z hz
    have h₁ := (angle_bounds (a := chargeAngle N x t p (Z (p,z))) (b := bandAngle x t
      (Z (p,z))) hz).1
    exact (Real.norm_of_nonneg (div_nonneg h₁ (sq_nonneg (Dk p)))).symm
  refine ⟨hZ,hl,hc,?_⟩
  rw [Measure.integral_compProd hc]
  simp_rw [he]
  exact hb

theorem Approximation.undamped {B : ℝ} (h : Approximation κ Z N x t B) :
    let U := evolution Z N x t
    let V := approximation Z x t
    Integrable (cutDensity U V) (brillouin ⊗ₘ κ) ∧ cutVariance N κ U V ≤ 4*B := by
  intro U V
  have hm := cutDensity_measurable (evolution_ok h.measurable N x t).measurable
    (approximation_ok h.measurable x t).measurable
  have he : ∀ᵐ p ∂brillouin ⊗ₘ κ, cutDensity U V p ≤ 4 * relativeCost Z N x t p :=
    h.positive.mono fun _ hp => cost_error hp N x t
  refine ⟨(h.integrable.const_mul 4).mono' hm.aestronglyMeasurable ?_,?_⟩
  · filter_upwards [he] with p hp
    rw [Real.norm_of_nonneg (cutDensity_nonneg _ _ _)]
    exact hp
  refine (div_le_div_of_nonneg_right (integral_mono_of_nonneg
    (.of_forall (cutDensity_nonneg U V)) (h.integrable.const_mul 4) he) (sq_nonneg _)).trans ?_
  rw [integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h.small (by norm_num)

end Kpz.Profile.Gauge
