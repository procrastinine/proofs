import Kpz.Transport.BondFourier
import Kpz.Transport.MomentsLimit
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
noncomputable section
open Filter Set Real MeasureTheory Matrix ProbabilityTheory
open scoped Topology ENNReal
namespace Kpz.Transport

open Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

theorem measurable_Ik (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) : Measurable (Ik q) := by
  let ν := IkP hqH hq0 hq
  have hc : Continuous ν := continuous_IkP hqH hq0 hq
  have hν : Measurable fun k => (ν k : Measure ℝ) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq isPiSystem_isOpen
    intro s hs
    have h := lowerSemicontinuous_iff_le_liminf.mpr (fun k : ℝ =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hc.tendsto k) hs)
    exact h.measurable
  have he (k : ℝ) : Ik q k = (2:ℝ≥0∞) • (ν k : Measure ℝ) := by
    change _ = (2:ℝ≥0∞) • (2:ℝ≥0∞)⁻¹ • Ik q k
    rw [smul_smul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_smul]
  simp_rw [show Ik q = fun k => (2:ℝ≥0∞) • (ν k : Measure ℝ) from funext he]
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable fun k => (2:ℝ≥0∞) * (ν k : Measure ℝ) s
  exact measurable_const.mul ((Measure.measurable_coe hs).comp hν)

def currentKernel (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) : Kernel ℝ ℝ :=
  ⟨Ik q, measurable_Ik hqH hq0 hq⟩
instance (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) : IsFiniteKernel (currentKernel hqH hq0 hq) :=
  ⟨⟨2,by norm_num,fun k => (Ik_univ hqH hq0 hq k).le⟩⟩

def jointCurrent (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) : Measure (ℝ × ℝ) :=
  brillouin ⊗ₘ currentKernel hqH hq0 hq

def localCurrent (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) : Measure ℝ :=
  (jointCurrent hqH hq0 hq).map Prod.snd

instance (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) : IsFiniteMeasure (jointCurrent hqH hq0 hq) := by
  unfold jointCurrent; infer_instance
instance (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) : IsFiniteMeasure (localCurrent hqH hq0 hq) := by
  unfold localCurrent; infer_instance

theorem localCurrent_apply (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {s : Set ℝ} (hs : MeasurableSet s) :
    localCurrent hqH hq0 hq s = ∫⁻ k, Ik q k s ∂brillouin := by
  rw [localCurrent,Measure.map_apply measurable_snd hs,jointCurrent,Measure.compProd_apply (measurable_snd hs)]
  rfl

theorem localCurrent_univ (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) : localCurrent hqH hq0 hq univ = 2 := by
  simp only [localCurrent_apply hqH hq0 hq MeasurableSet.univ,Ik_univ hqH hq0 hq,lintegral_const,measure_univ,mul_one]

def chargeCos (q : Matrix (Fin d) (Fin d) ℂ) (k t : ℝ) := ∑' x : ℤ, cos (k*x)*ct q t x
def bondVariance (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) := ∑' x : ℤ, |(x:ℝ)| * ct q t x

theorem local_kernel_integrable (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) :
    Integrable (kernT t) (localCurrent hqH hq0 hq) := by
  apply (integrable_const (t^2)).mono' (measurable_kernT t).aestronglyMeasurable
  exact ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (kernT_nonneg _ _)]; exact kernT_le _ _

theorem joint_kernel_integrable (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ => kernT t p.2) (jointCurrent hqH hq0 hq) := by
  apply (integrable_const (t^2)).mono' ((measurable_kernT t).comp measurable_snd).aestronglyMeasurable
  exact ae_of_all _ fun p => by change ‖kernT t p.2‖ ≤ _; rw [Real.norm_of_nonneg (kernT_nonneg _ _)]; exact kernT_le _ _

theorem localCurrent_kernel (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) :
    (∫ ω, kernT t ω ∂localCurrent hqH hq0 hq) = ∫ k, ∫ ω, kernT t ω ∂Ik q k ∂brillouin := by
  rw [localCurrent,integral_map measurable_snd.aemeasurable (measurable_kernT t).aestronglyMeasurable]
  exact Measure.integral_compProd (joint_kernel_integrable hqH hq0 hq t)

theorem cut_kernel_formula (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) :
    (∫ ω, kernT t ω ∂localCurrent hqH hq0 hq) = (∫ k, 2*(1-chargeCos q k t)/(Dk k)^2 ∂brillouin) ∧
      (∫ k, 2*(1-chargeCos q k t)/(Dk k)^2 ∂brillouin) = bondVariance q t := by
  obtain ⟨c,-,hX⟩ := exists_concrete_chain hd
  obtain ⟨X,hI,-,hct⟩ := hX q hqH hq0 hq
  have he (k : ℝ) : chargeCos q k t = Ckt X k t := by simp only [Ckt,chargeCos,hct]
  simp_rw [he]
  constructor
  · rw [localCurrent_kernel]
    apply integral_congr_ae
    filter_upwards [ae_brillouin_Dk] with k hk
    have h := X.one_sub_Ckt_eq_kern k t
    rw [hI] at h
    rw [h]; field_simp
  · rw [brillouin_spatial]
    simp only [bondVariance,X1,hct]

def bondWeight (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) : Measure (ℝ × ℝ) :=
  (jointCurrent hqH hq0 hq).withDensity fun p => ENNReal.ofReal (kernT t p.2)

def bondLaw (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (bondVariance q t))⁻¹ • bondWeight hqH hq0 hq t

theorem bondWeight_univ (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) :
    bondWeight hqH hq0 hq t univ = ENNReal.ofReal (bondVariance q t) := by
  have hs := cut_kernel_formula hd hqH hq0 hq t
  rw [bondWeight,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal
    (joint_kernel_integrable hqH hq0 hq t) (ae_of_all _ fun p => kernT_nonneg t p.2),jointCurrent,
    Measure.integral_compProd (joint_kernel_integrable hqH hq0 hq t)]
  exact congrArg ENNReal.ofReal ((localCurrent_kernel hqH hq0 hq t).symm.trans (hs.1.trans hs.2))

theorem bondLaw_prob (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {t : ℝ} (ht : 0 < bondVariance q t) :
    IsProbabilityMeasure (bondLaw hqH hq0 hq t) := by
  constructor
  rw [bondLaw,Measure.smul_apply,smul_eq_mul,bondWeight_univ hd,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top]
end Kpz.Transport
namespace Kpz.Main

open Kpz.Rows Kpz.Setting Kpz.ZeroMomentum
open Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

theorem cut_identity_full (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) :
    ‖∫ u in (0:ℝ)..t, U u (xv q)‖^2 = (∫ ω, kernT t ω ∂localCurrent hqH hq0 hq) ∧
      (∫ ω, kernT t ω ∂localCurrent hqH hq0 hq) = (∫ k, 2*(1-chargeCos q k t)/(Dk k)^2 ∂brillouin) ∧
      (∫ k, 2*(1-chargeCos q k t)/(Dk k)^2 ∂brillouin) = bondVariance q t := by
  obtain ⟨h₁,h₂⟩ := cut_kernel_formula hd hqH hq0 hq t
  exact ⟨(cut_identity q hqH hq0 hq t).trans (h₁.trans h₂).symm,h₁,h₂⟩
end Kpz.Main
