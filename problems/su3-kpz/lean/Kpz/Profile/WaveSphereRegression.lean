module

public import Kpz.Profile.WaveSphereTaylor
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.BorelCantelli

/-!
# Conditional moment assumptions for spherical paths

All stochastic estimates will use the radial conditional mean and
a fourth moment bound for short increments. The filtration can be
chosen separately on each incoming axis.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace Kpz.Profile.Sphere

open Steps Kpz.Profile.Sphere.Dyadic

/-- A measurable observable whose values lie in some compact set. -/
structure CompactObservable {Ω E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    (m : MeasurableSpace Ω) (f : Ω → E) : Prop where
  measurable : Measurable[m] f
  bound : ∃ K : Set E, IsCompact K ∧ ∀ ω, f ω ∈ K

namespace CompactObservable

section

variable {Ω E F : Type*} {m m' : MeasurableSpace Ω} [MeasurableSpace E] [TopologicalSpace E]
  [MeasurableSpace F] [TopologicalSpace F] {f : Ω → E} {g : Ω → F}

lemma mono (hf : CompactObservable m f) (h : m ≤ m') : CompactObservable m' f :=
  ⟨hf.measurable.mono h le_rfl,hf.bound⟩

lemma const (m : MeasurableSpace Ω) (y : E) : CompactObservable m (fun _ => y) :=
  ⟨measurable_const,{y},isCompact_singleton,fun _ => rfl⟩

lemma prod (hf : CompactObservable m f) (hg : CompactObservable m g) :
    CompactObservable m (fun ω => (f ω,g ω)) := by
  obtain ⟨K,hK,hk⟩ := hf.bound
  obtain ⟨L,hL,hl⟩ := hg.bound
  exact ⟨hf.measurable.prodMk hg.measurable,K ×ˢ L,hK.prod hL,fun ω => ⟨hk ω,hl ω⟩⟩

lemma map [OpensMeasurableSpace E] [BorelSpace F] (hf : CompactObservable m f)
    {T : E → F} (hT : Continuous T) : CompactObservable m (fun ω => T (f ω)) := by
  obtain ⟨K,hK,hk⟩ := hf.bound
  exact ⟨hT.measurable.comp hf.measurable,T '' K,hK.image hT,fun ω => ⟨_,hk ω,rfl⟩⟩

end

variable {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
  [MeasurableSpace E] {f : Ω → E}

lemma of_bound [ProperSpace E] (hf : Measurable[m] f)
    {B : ℝ} (h : ∀ ω, ‖f ω‖ ≤ B) : CompactObservable m f :=
  ⟨hf,Metric.closedBall 0 B,isCompact_closedBall _ _,
    fun ω => mem_closedBall_zero_iff.mpr (h ω)⟩

lemma integrable [OpensMeasurableSpace E] [SecondCountableTopology E]
    (hf : CompactObservable m f) (μ : @Measure Ω m) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨K,hK,hk⟩ := hf.bound
  obtain ⟨B,hb⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable B
    (Eventually.of_forall fun ω => hb _ (hk ω))

end CompactObservable

/-- The process has values on the unit sphere. Only nonnegative
times appear in the moment assumptions. -/
structure Path (Ω : Type*) (n : ℕ) where
  x : ℝ → Ω → Vec n
  unit : ∀ t ω, ‖x t ω‖ = 1

namespace Path

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ mΩ} {n : ℕ} {X : Path Ω n} {H s t h : ℝ} {A : Set Ω}

def mesh (X : Path Ω n) (m : ℕ) (ω : Ω) : Track n :=
  ⟨fun i => X.x (node m i) ω,fun _ => X.unit _ _⟩

/-- The increment estimates require no joint stochastic assumptions
between the two axes. -/
structure Radial (X : Path Ω n) (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (H : ℝ) : Prop where
  positive : 0 ≤ H
  adapted : ∀ t : ℝ, 0 ≤ t → Measurable[ℱ t] (X.x t)
  mean : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t-s ≤ 1 →
    ∃ a : ℝ, a ≤ 1 ∧ μ[X.x t | ℱ s] =ᵐ[μ] fun ω => a • X.x s ω
  fourth : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t-s ≤ 1 →
    ∀ᵐ ω ∂μ, μ[fun ω => dist (X.x s ω) (X.x t ω)^4 | ℱ s] ω ≤ H*(t-s)^2

namespace Radial

omit [IsProbabilityMeasure μ] in
lemma obs (hX : X.Radial μ ℱ H) (ht : 0 ≤ t) : CompactObservable (ℱ t) (X.x t) :=
  CompactObservable.of_bound (hX.adapted _ ht) (fun ω => (X.unit _ ω).le)

omit [IsProbabilityMeasure μ] in
lemma chord (hX : X.Radial μ ℱ H) (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) :
    CompactObservable mΩ (fun ω => dist (X.x s ω) (X.x t ω)^k) :=
  (((hX.obs hs).mono (ℱ.le _)).prod ((hX.obs ht).mono (ℱ.le _))).map
    (show Continuous (fun y : Vec n × Vec n => dist y.1 y.2^k) by fun_prop)

lemma test_mean (hX : X.Radial μ ℱ H) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t-s ≤ 1)
    {J : Ω → Vec n →L[ℝ] ℝ} (hJ : CompactObservable (ℱ s) J)
    (hA : MeasurableSet[ℱ s] A) :
    ∃ a : ℝ, a ≤ 1 ∧
      (∫ ω in A, J ω (X.x t ω) ∂μ) = a * (∫ ω in A, J ω (X.x s ω) ∂μ) := by
  obtain ⟨a,ha,he⟩ := hX.mean s t hs hst ht
  have hXt := (hX.obs (hs.trans hst)).mono (ℱ.le _)
  have hab : Continuous (fun p : (Vec n →L[ℝ] ℝ) × Vec n => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hi := (((hJ.mono (ℱ.le _)).prod hXt).map hab).integrable μ
  have hh := condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.id ℝ (Vec n →L[ℝ] ℝ)) hJ.measurable.stronglyMeasurable hi
    (hXt.integrable μ)
  refine ⟨a,ha,?_⟩
  rw [← setIntegral_condExp (ℱ.le _) hi hA,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hh,ae_restrict_of_ae he] with ω h₁ h₂
  refine h₁.trans ?_
  change J ω (μ[X.x t | ℱ s] ω) = _
  rw [h₂,map_smul,smul_eq_mul]

lemma weighted_fourth (hX : X.Radial μ ℱ H) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t-s ≤ 1) {W : Ω → ℝ} (hW : CompactObservable (ℱ s) W)
    (hp : ∀ ω, 0 ≤ W ω) (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, W ω * dist (X.x s ω) (X.x t ω)^4 ∂μ) ≤
      (∫ ω in A, W ω ∂μ) * (H*(t-s)^2) := by
  have hc := hX.chord hs (hs.trans hst) 4
  have hw := hW.mono (ℱ.le _)
  have hi := ((hw.prod hc).map (show Continuous (fun p : ℝ × ℝ => p.1*p.2)
    by fun_prop)).integrable μ
  have hh := condExp_mul_of_stronglyMeasurable_left hW.measurable.stronglyMeasurable hi
    (hc.integrable μ)
  rw [← setIntegral_condExp (ℱ.le _) hi hA,← integral_mul_const]
  refine integral_mono_ae integrable_condExp.integrableOn
    (((hw.integrable μ).mul_const _).integrableOn) ?_
  filter_upwards [ae_restrict_of_ae hh,ae_restrict_of_ae (hX.fourth s t hs hst ht)]
    with ω h₁ h₂
  exact h₁.le.trans (mul_le_mul_of_nonneg_left h₂ (hp ω))

lemma fourth_time (hX : X.Radial μ ℱ H) {b c : ℝ} (hs : 0 ≤ s)
    (hb : s ≤ b) (hc : b ≤ c) (hh : c-b ≤ h) (ht : h ≤ 1)
    {W : Ω → ℝ} (hW : CompactObservable (ℱ s) W)
    (hp : ∀ ω, 0 ≤ W ω) (hA : MeasurableSet[ℱ s] A) :
    Integrable (fun ω => W ω * dist (X.x b ω) (X.x c ω)^4) μ ∧
      (∫ ω in A, W ω * dist (X.x b ω) (X.x c ω)^4 ∂μ) ≤
        (∫ ω in A, W ω ∂μ) * (H*h^2) := by
  have hm := (hW.mono (ℱ.le _)).prod (hX.chord (hs.trans hb) ((hs.trans hb).trans hc) 4)
  have he := hX.weighted_fourth (hs.trans hb) hc (hh.trans ht)
    (hW.mono (ℱ.mono hb)) hp (ℱ.mono hb _ hA)
  refine ⟨(hm.map (show Continuous (fun p : ℝ × ℝ => p.1*p.2) by fun_prop)).integrable μ,
    he.trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg hp))⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hc) hh _) hX.positive

lemma weighted_width (hX : X.Radial μ ℱ H) {b : ℝ} (hs : 0 ≤ s)
    (hb : s ≤ b) (ht : b ≤ t) (hh : t-s ≤ h) (hh' : h ≤ 1)
    {W : Ω → ℝ} (hW : CompactObservable (ℱ s) W)
    (hp : ∀ ω, 0 ≤ W ω) (hA : MeasurableSet[ℱ s] A) :
    let D := fun ω => width (X.x s ω) (X.x b ω) (X.x t ω)
    Integrable (fun ω => W ω * D ω^4) μ ∧
      (∫ ω in A, W ω * D ω^4 ∂μ) ≤ (∫ ω in A, W ω ∂μ) * (3*H*h^2) := by
  intro D
  have h₁ := hX.fourth_time hs le_rfl hb (show b-s ≤ h by linarith) hh' hW hp hA
  have h₂ := hX.fourth_time hs hb ht (show t-b ≤ h by linarith) hh' hW hp hA
  have h₃ := hX.fourth_time hs le_rfl (hb.trans ht) hh hh' hW hp hA
  have hD : Measurable D := by
    have ha := (hX.obs hs).mono (ℱ.le _)
    have hc := (hX.obs (hs.trans hb)).mono (ℱ.le _)
    have hd := (hX.obs ((hs.trans hb).trans ht)).mono (ℱ.le _)
    exact ((ha.measurable.dist hc.measurable).sup (hc.measurable.dist hd.measurable)).sup
      (ha.measurable.dist hd.measurable)
  have hle : ∀ ω, W ω * D ω^4 ≤ W ω * dist (X.x s ω) (X.x b ω)^4 +
      W ω * dist (X.x b ω) (X.x t ω)^4 + W ω * dist (X.x s ω) (X.x t ω)^4 := by
    intro ω
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (width_four _ _ _) (hp ω)
  have hnon : ∀ ω, 0 ≤ W ω * D ω^4 := fun ω => mul_nonneg (hp ω) (by positivity)
  have hi := (h₁.1.add h₂.1).add h₃.1
  refine ⟨hi.mono' (((hW.mono (ℱ.le _)).measurable.mul (hD.pow_const _)).aestronglyMeasurable)
    (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hnon ω)]; exact hle ω),
    (integral_mono_of_nonneg (Eventually.of_forall hnon) hi.integrableOn
      (Eventually.of_forall hle)).trans ?_⟩
  rw [integral_add' (h₁.1.add h₂.1).integrableOn h₃.1.integrableOn,
    integral_add' h₁.1.integrableOn h₂.1.integrableOn]
  linarith only [h₁.2,h₂.2,h₃.2]

end Radial
end Path
end Kpz.Profile.Sphere
