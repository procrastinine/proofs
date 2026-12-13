import Kpz.Headline.TraceDiscreteTime
import Kpz.Headline.TraceAnchorMean
import Kpz.Profile.LimitProfile

/-!
# Vanishing attenuation for an individual phase

Testing a window against a second independent copy with all signs
reversed cancels its imaginary exponent. The comparison for adjacent
widths therefore bounds the integrated attenuation by itself. This
also controls the error from replacing a single damped phase by a
squared distance on the unit circle.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


open Kpz.Profile.Cut.JointRows

variable {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {C : Cutoff} {B e N x t : ℝ}

lemma attenuation_error {a z : ℝ} (ha : 0 ≤ a) :
    |damped a 0 z - ‖UniformColour.phase z-1‖^2| ≤ damped (a+a) 0 0 := by
  have h₁ : 0 ≤ 1-exp (-a) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have h₂ : exp (-(a+a)) ≤ exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have h₀ : (1:ℂ) = UniformColour.phase 0 := by simp [UniformColour.phase]
  rw [h₀,chord,damped,damped,zero_sub,cos_neg,sub_zero,sub_zero,cos_zero,mul_one]
  have hc := mul_le_of_le_one_right h₁ (cos_le_one z)
  have hd := mul_le_of_le_one_right h₁ (abs_cos_le_one z)
  rw [←abs_of_nonneg h₁,←abs_mul] at hd
  rw [abs_of_nonneg h₁] at hd
  rw [abs_le] at hd ⊢
  constructor <;> linarith only [hd,h₂]

def selfDamping (A : Ω → ℝ) (y : Ω) :=
  damped (A y+A y) 0 0

lemma Version.self_damping [SFinite D.ν] (hf : Version D F G) (hi : Isometry D G Q)
    (w : Cell.Window C d B e N) (x t : ℝ) :
    (∀ y, 0 ≤ chargeLoss C G e x t y) ∧
    Integrable (selfDamping (chargeLoss C G e x t)) D.ν ∧
    (∫ y, selfDamping (chargeLoss C G e x t) y ∂D.ν) =
      2*continuumCost Q w.bounds w.positive w.positive x t := by
  let U := strip hf.measurable hf.unit w x t
  let V := strip hf.measurable hf.unit w (-x) (-t)
  obtain ⟨L⟩ := (U.both V).lists hi
  obtain ⟨ha,hi',he⟩ := L.average
  simp only [reading_neg,Anchor.conjugate,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,zero_add,
    add_neg_cancel] at ha hi' he
  exact ⟨fun y => by linarith [ha y],hi',he⟩

theorem Model.window_error (h : Model D F q) (hf : Version D F G)
    (w : Cell.Window C d B e N) (x t : ℝ) :
    |2*Cell.profile (normalizedProbe q) C w.bounds.one e x t -
      lpNorm (oscillation C G e x t - 1) 2 D.ν ^ 2| ≤
      2*continuumCost (normalizedProbe q) w.bounds w.positive w.positive x t := by
  let := h.finite
  let U := strip hf.measurable hf.unit w x t
  have hi := hf.isometry h.isometry
  obtain ⟨L⟩ := U.lists hi
  obtain ⟨ha,h₁,h₂⟩ := L.average
  obtain ⟨_,h₃,h₄⟩ := hf.self_damping hi w x t
  have hm := h.oscillation_memLp hf C w.positive w.small x t
  have hs := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hp : Cell.profile (normalizedProbe q) C w.bounds.one e x t =
      (windowLaw C d w.bounds.one w.positive x t).cost (normalizedProbe q) := by
    rw [Cell.profile,dite_eq_left w.positive]
    rfl
  rw [hp,←h₂,second_norm hm,←integral_sub h₁ hs,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (h₁.sub hs).norm h₃ (fun z => ?_)).trans_eq h₄
  rw [Real.norm_eq_abs]
  exact attenuation_error (ha z)

lemma small_rpow {r : ℝ} (hr : 0 < r) (A : ℝ) :
    Tendsto (fun e : ℝ => A*e^r) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun e : ℝ => e^r) 0 :=
    (Real.continuous_rpow_const hr.le).continuousAt
  simpa only [Real.zero_rpow hr.ne',mul_zero] using (h.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).const_mul A

set_option maxHeartbeats 1000000 in
theorem Model.damping_rate (h : Model D F q) (b : UniformBounds C d B) (x t : ℝ) :
    ∃ R : ℝ, ∀ (e : ℝ) (he : 0 < e), e < 1/4 →
      2*continuumCost (normalizedProbe q) b he he x t ≤ R*e^(1/3:ℝ) := by
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d h.dimension
  obtain ⟨κ,hκ,J,hJ⟩ := Kpz.Profile.Cut.exists_physical hS hP h.hermitian h.nonzero h.traceless
  have hr := (J.continuation h.hermitian h.traceless).harmonic hJ hP h.traceless
  obtain ⟨H,δ,A,hv⟩ := (hr.derivative h.dimension h.hermitian h.traceless h.nonzero C).theory
    b h.hermitian h.traceless h.nonzero
  let L := 1+|x|+|t|
  have hL : 1 ≤ L := by unfold L; linarith [abs_nonneg x,abs_nonneg t]
  refine ⟨14*windowRemainder A H L,?_⟩
  intro e he₀ he'
  have hu : 4 < e⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) he₀,←one_div]
    exact he'
  have hu' : e⁻¹ ≤ 2*e⁻¹ := by linarith
  have hx : 1+|x|+|t| ≤ L*(e⁻¹)^(1/32:ℝ) :=
    le_mul_of_one_le_right (by positivity)
      (one_le_rpow (by linarith) (by norm_num))
  have hc := continuum_neighbour (Q := normalizedProbe q) hv hu le_rfl hu' hL hx
  simp only [Real.inv_rpow he₀.le,Real.rpow_neg he₀.le,inv_inv] at hc
  exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem Model.undamp (h : Model D F q) (hf : Version D F G)
    (C : Cutoff) (x t : ℝ) :
    Tendsto (fun e : ℝ => 2*classicalPhase (normalizedProbe q) C e x t -
      lpNorm (oscillation C G e x t - 1) 2 D.ν ^ 2) (𝓝[>] 0) (𝓝 0) := by
  let b := (uniform_bounds C (NeZero.one_le : 1 ≤ d)).choose_spec
  obtain ⟨R,hr⟩ := h.damping_rate b x t
  refine squeeze_zero_norm' ?_ (small_rpow (by norm_num : (0:ℝ)<1/3) R)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with e he he'
  rw [Real.norm_eq_abs]
  exact (h.window_error hf (classical_window b he he') x t).trans (hr e he he')

set_option maxHeartbeats 1200000 in
theorem Model.phase_limit (h : Model D F q) (hf : Version D F G)
    (hS : SpatialEstimate D G C) (hT : TemporalEstimate D G C)
    (x : ℝ) (ht : t = 0 ∨ t = 1) :
    Tendsto (fun e : ℝ => 2*classicalPhase (normalizedProbe q) C e (-x) t)
      (𝓝[>] 0) (𝓝 (lpNorm (D.space x - fun y => UniformColour.phase (t*D.ω y)) 2 D.ν ^ 2)) := by
  let f := fun y => UniformColour.phase (t*D.ω y)
  obtain ⟨K,hK,hc⟩ := hT
  obtain ⟨A,_,ha⟩ := hS |x| (abs_nonneg _)
  have hj : Tendsto (fun e => lpNorm (oscillation C G e (-x) t - 1) 2 D.ν)
      (𝓝[>] 0) (𝓝 (lpNorm (D.space x-f) 2 D.ν)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
      (small_rpow (by norm_num : (0:ℝ)<1/6) (A+K)).eventually (gt_mem_nhds hε)]
      with e he hu hε'
    have he₀ : 0 < e := he
    have hs := ha e he₀ hu x (le_mul_of_one_le_right (abs_nonneg x)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos he₀ (by linarith) (by norm_num)))
    have hv : Close D.ν (oscillation C G e 0 t) f (K*e^(1/6:ℝ)) := by
      rcases ht with rfl|rfl
      · have hh : oscillation C G e 0 0 - f = 0 := by
          ext y
          simp [oscillation,reading,f]
        constructor <;> rw [hh]
        · exact MemLp.zero
        · rw [lpNorm_zero]
          positivity
      · simpa only [f,one_mul,Cut.velocity,Function.comp_def] using hc e he₀ hu
    have hb := h.oscillation_memLp hf C he₀ hu (-x) t
    have hp : MemLp (oscillation C G e x 0 - oscillation C G e 0 t) 2 D.ν := by
      have h₁ := h.oscillation_memLp hf C he₀ hu x 0
      have h₂ := h.oscillation_memLp hf C he₀ hu 0 t
      simpa only [sub_sub_sub_cancel_right] using h₁.sub h₂
    have hd : lpNorm (oscillation C G e (-x) t - 1) 2 D.ν =
        lpNorm (oscillation C G e x 0 - oscillation C G e 0 t) 2 D.ν := by
      rw [← toReal_eLpNorm,← toReal_eLpNorm]
      apply congrArg ENNReal.toReal
      refine eLpNorm_congr_norm_ae hb.aestronglyMeasurable hp.aestronglyMeasurable
        (.of_forall fun y => ?_)
      simp only [Pi.sub_apply,oscillation,Function.comp_apply,Pi.one_apply]
      rw [norm_sub_rev,phase_sub]
      congr 3
      simp only [reading,zero_mul,add_zero,zero_add]
      ring
    rw [hd,Real.dist_eq]
    refine ((hs.sub hv).compare hp).2.trans_lt ?_
    rwa [← add_mul]
  have hr := (h.undamp hf C (-x) t).add (hj.pow 2)
  simpa only [zero_add,sub_add_cancel,f] using hr

theorem Model.unit_time (h : Model D F q) (hf : Version D F G)
    (hS : SpatialEstimate D G C) (hT : TemporalEstimate D G C) (x : ℝ) :
    Tendsto (fun e : ℝ => 2*classicalPhase (normalizedProbe q) C e (-x) 1)
      (𝓝[>] 0) (𝓝 (D.limitNorm x ^ 2)) := by
  simpa only [one_mul,Cut.limitNorm,Cut.velocity,Function.comp_def] using
    h.phase_limit hf hS hT x (Or.inr rfl)

end Kpz.Headline.Static
