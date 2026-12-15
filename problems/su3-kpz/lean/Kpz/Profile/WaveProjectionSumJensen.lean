module

public import Kpz.Profile.WaveProjectionSumBounds

/-!
# Conditional concavity with a random past

Lieb concavity gives an estimate on every event in the past
sigma algebra when the first matrix is fixed. Approximate a bounded
adapted first matrix by simple functions taking values in the same
order interval and use the common trace bound to pass to the limit.
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum

variable {n : ℕ}

open Set MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A B C : Ω → Operator n} {P Q : Operator n}

private lemma fixed (hm : m ≤ mΩ) (hB : AEStronglyMeasurable B μ)
    (hC : AEStronglyMeasurable C μ) (hb : ∀ᵐ w ∂μ, B w ∈ Icc 1 Q)
    (hc : ∀ᵐ w ∂μ, C w ∈ Icc 1 Q) (he : μ[B | m] =ᵐ[μ] C)
    {a : Operator n} (ha : a ∈ Icc 0 P) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫ w in s, potential a (B w) ∂μ ≤ ∫ w in s, potential a (C w) ∂μ := by
  have hi : Integrable (potential a ∘ B) μ :=
    integrable_potential aestronglyMeasurable_const hB (Eventually.of_forall fun _ => ha) hb
  have hj : Integrable (potential a ∘ C) μ :=
    integrable_potential aestronglyMeasurable_const hC (Eventually.of_forall fun _ => ha) hc
  have hk := ConcaveOn.condExp_map_le hm (concave_above_one ha.1.posSemidef.isHermitian)
    (continuous_potential a).upperSemicontinuousOn (hb.mono fun _ h => h.1) isClosed_Ici
    (integrable_input hB hb) hi
  refine (setIntegral_condExp hm hi hs).symm.trans_le (integral_mono_ae
    integrable_condExp.integrableOn hj.integrableOn (ae_restrict_of_ae ?_))
  filter_upwards [hk,he] with w hw hw'
  simpa only [Function.comp_apply,hw'] using hw

private lemma partition (S : Ω → Operator n) (R : Finset (Operator n))
    (hr : ∀ a, a ∈ R ↔ a ∈ range S) (hs : ∀ a, MeasurableSet (S ⁻¹' {a}))
    (hS : ∀ w, S w ∈ Icc 0 P)
    (hB : AEStronglyMeasurable B μ) (hb : ∀ᵐ w ∂μ, B w ∈ Icc 1 Q) :
    (∫ w, potential (S w) (B w) ∂μ) =
      ∑ a ∈ R, ∫ w in S ⁻¹' {a}, potential a (B w) ∂μ := by
  classical
  have hi (a : Operator n) (ha : a ∈ R) :
      Integrable ((S ⁻¹' {a}).indicator (fun w => potential a (B w))) μ := by
    apply Integrable.indicator _ (hs a)
    obtain ⟨w,rfl⟩ := (hr a).mp ha
    exact integrable_potential aestronglyMeasurable_const hB (Eventually.of_forall fun _ => hS w) hb
  simp_rw [← integral_indicator (hs _)]
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards with w
  rw [Finset.sum_eq_single_of_mem (S w) ((hr (S w)).mpr ⟨w,rfl⟩)]
  · simp
  intro b _ h
  exact indicator_of_notMem (show w ∉ S ⁻¹' {b} from Ne.symm h) _

private lemma approx {Ω : Type*} [m : MeasurableSpace Ω] {A : Ω → Operator n}
    (hA : StronglyMeasurable A) (hp : 0 ≤ P) :
    ∃ S : ℕ → Ω → Operator n, ∃ R : ℕ → Finset (Operator n),
      (∀ j a, a ∈ R j ↔ a ∈ range (S j)) ∧
      (∀ j a, MeasurableSet ((S j) ⁻¹' {a})) ∧
      (∀ j, StronglyMeasurable (S j)) ∧
      (∀ j w, S j w ∈ Icc 0 P) ∧
      (∀ w, A w ∈ Icc 0 P → Tendsto (fun j => S j w) atTop (𝓝 (A w))) := by
  classical
  let : MeasurableSpace (Operator n) := borel _
  have : BorelSpace (Operator n) := ⟨rfl⟩
  have h₀ : 0 ∈ Icc (0 : Operator n) P := ⟨le_rfl,hp⟩
  let S := SimpleFunc.approxOn A hA.measurable (Icc 0 P) 0 h₀
  exact ⟨fun j => S j,fun j => (S j).range,fun _ _ => SimpleFunc.mem_range,
    fun j a => (S j).measurableSet_fiber a,fun j => (S j).stronglyMeasurable,
    SimpleFunc.approxOn_mem hA.measurable h₀,
    fun _ hw => SimpleFunc.tendsto_approxOn hA.measurable h₀ (subset_closure hw)⟩

theorem adapted_jensen (hm : m ≤ mΩ) (hA : StronglyMeasurable[m] A)
    (hB : AEStronglyMeasurable B μ) (hC : AEStronglyMeasurable C μ)
    (hp : 0 ≤ P) (ha : ∀ᵐ w ∂μ, A w ∈ Icc 0 P)
    (hb : ∀ᵐ w ∂μ, B w ∈ Icc 1 Q) (hc : ∀ᵐ w ∂μ, C w ∈ Icc 1 Q)
    (he : μ[B | m] =ᵐ[μ] C) :
    ∫ w, potential (A w) (B w) ∂μ ≤ ∫ w, potential (A w) (C w) ∂μ := by
  obtain ⟨S,R,hr,hs,hsm,hS,htS⟩ := @approx n P Ω m A hA hp
  have ht {F : Ω → Operator n} (hF : AEStronglyMeasurable F μ)
      (hf : ∀ᵐ w ∂μ, F w ∈ Icc 1 Q) :
      Tendsto (fun j => ∫ w, potential (S j w) (F w) ∂μ)
        atTop (𝓝 (∫ w, potential (A w) (F w) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => potential P Q) (fun j =>
      measurable_potential ((hsm j).mono hm).aestronglyMeasurable hF
        (hf.mono fun _ h => h.1)) (integrable_const _) (fun j =>
          hf.mono fun w hw => norm_potential_le (hS j w) hw) ?_
    filter_upwards [ha] with w hw
    exact (continuous_past (F w)).continuousAt.tendsto.comp
      (htS w hw)
  refine le_of_tendsto_of_tendsto (ht hB hb) (ht hC hc) (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [partition (S j) (R j) (hr j) (fun a => hm _ (hs j a)) (hS j) hB hb,
    partition (S j) (R j) (hr j) (fun a => hm _ (hs j a)) (hS j) hC hc]
  refine Finset.sum_le_sum fun a ha => fixed (P:=P) hm hB hC hb hc he ?_ (hs j a)
  obtain ⟨w,rfl⟩ := (hr j a).mp ha
  exact hS j w

end Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum
