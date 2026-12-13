module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Sequences

/-!
# Common null sets for continuous families of nonnegative tests

A first-moment inequality known almost everywhere for a fixed parameter
can be imposed on a countable dense set. Fatou's lemma extends the
inequality to every parameter when each sample and the proposed upper
bound are continuous. The region of validity may depend on the base point.
-/

@[expose] public section
noncomputable section

open Filter TopologicalSpace Set MeasureTheory
open scoped Topology

namespace Kpz.Profile.Cut

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  [TopologicalSpace Y] [FirstCountableTopology Y] [SeparableSpace Y]
  {μ : Measure X}

omit [FirstCountableTopology Y] [SeparableSpace Y] in
lemma bound_at_limit {f : Y → Ω → ℝ} {b : Y → ℝ} {ν : Measure Ω}
    (hm : ∀ y, Measurable (f y)) (hn : ∀ y ω, 0 ≤ f y ω)
    (hc : ∀ ω, Continuous (fun y => f y ω)) (hb : Continuous b)
    {u : ℕ → Y} {y : Y} (hu : Tendsto u atTop (𝓝 y))
    (h : ∀ᶠ n in atTop, Integrable (f (u n)) ν ∧ ∫ ω, f (u n) ω ∂ν ≤ b (u n)) :
    Integrable (f y) ν ∧ ∫ ω, f y ω ∂ν ≤ b y := by
  have ht : Tendsto (fun n => b (u n)) atTop (𝓝 (b y)) := hb.continuousAt.tendsto.comp hu
  have hp : 0 ≤ b y :=
    ge_of_tendsto ht (h.mono fun n hn' => (integral_nonneg (hn _)).trans hn'.2)
  have hf : ∫⁻ ω, ENNReal.ofReal (f y ω) ∂ν ≤ ENNReal.ofReal (b y) := by
    calc
      _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (f (u n) ω)) atTop ∂ν := by
        apply lintegral_congr
        intro ω
        have hv : Tendsto (fun n => f (u n) ω) atTop (𝓝 (f y ω)) :=
          (hc ω).continuousAt.tendsto.comp hu
        exact (ENNReal.tendsto_ofReal hv).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (f (u n) ω) ∂ν) atTop :=
        lintegral_liminf_le (fun n => (hm _).ennreal_ofReal)
      _ ≤ liminf (fun n => ENNReal.ofReal (b (u n))) atTop := by
        refine liminf_le_liminf ?_
        filter_upwards [h] with n hn'
        rw [← ofReal_integral_eq_lintegral_ofReal hn'.1 (.of_forall (hn _))]
        exact ENNReal.ofReal_le_ofReal hn'.2
      _ = _ := (ENNReal.tendsto_ofReal ht).liminf_eq
  have hi : Integrable (f y) ν := ⟨(hm y).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall (hn y))).mpr (hf.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (hn y))] at hf
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hp).mp hf⟩

theorem simultaneous_bound (ν : X → Measure Ω) (f : X → Y → Ω → ℝ)
    (b : X → Y → ℝ) (s : X → Set Y)
    (hm : ∀ x y, Measurable (f x y)) (hn : ∀ x y ω, 0 ≤ f x y ω)
    (hc : ∀ x ω, Continuous (fun y => f x y ω)) (hb : ∀ x, Continuous (b x))
    (hs : ∀ x, IsOpen (s x))
    (h : ∀ y, ∀ᵐ x ∂μ, y ∈ s x →
      Integrable (f x y) (ν x) ∧ ∫ ω, f x y ω ∂ν x ≤ b x y) :
    ∀ᵐ x ∂μ, ∀ y ∈ s x, Integrable (f x y) (ν x) ∧ ∫ ω, f x y ω ∂ν x ≤ b x y := by
  cases isEmpty_or_nonempty Y with
  | inl h₀ => exact .of_forall fun x y => isEmptyElim y
  | inr h₀ =>
    filter_upwards [ae_all_iff.mpr fun n : ℕ => h (denseSeq Y n)] with x hx y hy
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq Y y)
    refine bound_at_limit (hm x) (hn x) (hc x) (hb x) ht ?_
    filter_upwards [ht.eventually ((hs x).mem_nhds hy)] with n hn'
    obtain ⟨m,hm'⟩ := hu n
    rw [← hm'] at hn' ⊢
    exact hx m hn'

end Kpz.Profile.Cut
