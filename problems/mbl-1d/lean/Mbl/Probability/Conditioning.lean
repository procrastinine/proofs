module

public import Mbl.Probability.Projection

/-!
# Conditional concentration with arbitrary exterior data

Suppose that, after fixing one observation, a coordinate resampling can
still vary a chosen field without changing the other selected fields.
Then their joint conditional distribution has the same interval bound,
up to the expansion factor. The observation may include interactions,
all exterior fields, and any other data unchanged by that resampling.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter
open scoped ENNReal

namespace Mbl.Probability

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Disintegrate a pair by first sampling its first component and then
sampling the second component with that information included. -/
lemma condDistrib_pair {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    [StandardBorelSpace Z] [StandardBorelSpace W] [Nonempty Z] [Nonempty W]
    {μ : Measure X} [IsFiniteMeasure μ] {U : X → Y} {V : X → Z} {T : X → W}
    (hu : Measurable U) (hv : Measurable V) (ht : Measurable T) :
    condDistrib (fun x => (V x,T x)) U μ =ᵐ[μ.map U]
      (condDistrib V U μ ⊗ₖ condDistrib T (fun x => (U x,V x)) μ) := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hu (hv.prodMk ht) ?_
  let e : ((Y × Z) × W) ≃ᵐ (Y × Z × W) := MeasurableEquiv.prodAssoc
  let ν := condDistrib V U μ
  let K := condDistrib T (fun x => (U x,V x)) μ
  have h : ((μ.map U) ⊗ₘ (ν ⊗ₖ K)).map e.symm =
      μ.map (fun x => ((U x,V x),T x)) := by
    rw [Measure.compProd_assoc, compProd_map_condDistrib hu.aemeasurable hv.aemeasurable,
      compProd_map_condDistrib (hu.prodMk hv).aemeasurable ht.aemeasurable]
  have he := congrArg (Measure.map e) h
  rw [Measure.map_map e.measurable e.symm.measurable,
    show e ∘ e.symm = id from e.toEquiv.self_comp_symm, Measure.map_id,
    Measure.map_map e.measurable ((hu.prodMk hv).prodMk ht)] at he
  exact he.symm

variable {I J : Type*} [DecidableEq I] [DecidableEq J] [Countable J]
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {i : I} {j : J}
    {ρ β κ : ℝ}

/-- The conditional law of the selected fields given arbitrary exterior
data. The coordinate chosen for j must preserve the exterior data and
all other selected fields. -/
theorem ConditionalBound.conditioned (hi : ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hκ : 0 < κ)
    {U : (I → ℝ) → Y} {F : (I → ℝ) → J → ℝ} (hu : Measurable U) (hf : Measurable F)
    (hobs : ∀ x t, U (update x i t) = U x)
    (hfix : ∀ x t, eraseField j (F (update x i t)) = eraseField j (F x))
    (hexp : ∀ x s t, κ * |s - t| ≤ |F (update x i s) j - F (update x i t) j|) :
    ∀ᵐ y ∂μ.map U, ConditionalBound (condDistrib F U μ y) j (powerLaw (ρ / κ ^ β) β) := by
  let V := eraseField j ∘ F
  let T (x : I → ℝ) := F x j
  let R := fun p : (J → ℝ) × ℝ => update p.1 j p.2
  let L := powerLaw (ρ / κ ^ β) β
  have hv : Measurable V := (measurable_eraseField _).comp hf
  have ht : Measurable T := (measurable_pi_apply _).comp hf
  have hr : Measurable R := measurable_replace _
  let A := fun x => (U x,V x)
  have ha : Measurable A := hu.prodMk hv
  let K := condDistrib T A μ
  let ν := condDistrib V U μ
  have hk : ∀ᵐ a ∂μ.map A, IntervalBound (K a) L :=
    intervalBound_condDistrib_of_inter ha ht (by positivity) hβ
      (hi.inter_preimage hκ ha ht (fun x t => Prod.ext (hobs x t) (hfix x t)) hexp)
  have hk' : ∀ᵐ y ∂μ.map U, ∀ᵐ z ∂ν y, IntervalBound (K (y,z)) L := by
    refine Measure.ae_ae_of_ae_compProd (p := fun a => IntervalBound (K a) L) ?_
    rw [compProd_map_condDistrib hu.aemeasurable hv.aemeasurable]
    exact hk
  have hn : ν =ᵐ[μ.map U] (condDistrib F U μ).map (eraseField j) :=
    condDistrib_comp hu.aemeasurable hf.aemeasurable (measurable_eraseField _)
  have hpair := condDistrib_pair (μ := μ) hu hv ht
  have hre : condDistrib F U μ =ᵐ[μ.map U]
      (condDistrib (fun x => (V x,T x)) U μ).map R := by
    have h := condDistrib_comp (μ := μ) hu.aemeasurable (hv.prodMk ht).aemeasurable hr
    rw [show R ∘ (fun x => (V x,T x)) = F by
      ext x k
      simp [R,V,T,eraseField]] at h
    exact h
  filter_upwards [hk', hn, hpair, hre] with y hy hν hp he
  rw [Kernel.map_apply _ (measurable_eraseField _) y] at hν
  rw [Kernel.map_apply _ hr y, hp] at he
  refine ⟨fun z => K (y,eraseField j z), ?_, ?_⟩
  · rw [hν] at hy
    exact ae_of_ae_map (p := fun z => IntervalBound (K (y,z)) L)
      (measurable_eraseField j).aemeasurable hy
  · intro S hS
    have hs := hS.preimage hr
    let K' := K.comap (Prod.mk y) (measurable_const.prodMk measurable_id)
    calc
      _ = ((ν ⊗ₖ K) y) (R ⁻¹' S) := by rw [← Measure.map_apply hr hS]; exact congrArg (· S) he
      _ = ∫⁻ z, K' z (Prod.mk z ⁻¹' (R ⁻¹' S)) ∂ν y := Kernel.compProd_apply hs ν K y
      _ = _ := by
        rw [hν, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (measurable_eraseField j)]
        simp only [K', Kernel.comap_apply, Set.preimage_preimage, R, eraseField, update_idem]

/-- In particular the entire law on an arbitrary set of selected fields
keeps its conditional interval bounds after fixing exterior data. -/
theorem conditioned_selection (σ : J ↪ I)
    (hμ : ∀ j, ConditionalBound μ (σ j) (powerLaw ρ β)) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    {U : (I → ℝ) → Y} (hu : Measurable U)
    (hobs : ∀ x j t, U (update x (σ j) t) = U x) :
    ∀ᵐ y ∂μ.map U, ∀ j, ConditionalBound
      (condDistrib (fun x => x ∘ σ) U μ y) j (powerLaw ρ β) := by
  refine ae_all_iff.mpr fun j => ?_
  have hf : Measurable (fun x : I → ℝ => x ∘ σ) :=
    Measurable.of_eval fun k => measurable_pi_apply (σ k)
  have h := (hμ j).conditioned (j := j) hρ hβ one_pos hu hf (fun x => hobs x j)
    (fun x t => ?_) (fun x s t => ?_)
  · simpa only [Real.one_rpow, div_one] using h
  · ext k
    by_cases h : k = j
    · subst k
      simp [eraseField]
    · simp only [eraseField, update_of_ne h, comp_apply, update_of_ne (σ.injective.ne h)]
  · simp only [comp_apply, update_self, one_mul, le_refl]

section Joint

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {ν : Measure X} [IsProbabilityMeasure ν] {U : X → Y} {F : X → Z}
    {P : Y → Z → Prop}

lemma ae_conditioned (hu : Measurable U) (hf : Measurable F)
    (hp : MeasurableSet {p : Y × Z | P p.1 p.2}) (h : ∀ᵐ x ∂ν, P (U x) (F x)) :
    ∀ᵐ y ∂ν.map U, ∀ᵐ z ∂condDistrib F U ν y, P y z := by
  refine Measure.ae_ae_of_ae_compProd (p := fun p => P p.1 p.2) ?_
  rw [compProd_map_condDistrib hu.aemeasurable hf.aemeasurable]
  exact (ae_map_iff (hu.prodMk hf).aemeasurable hp).mpr h

theorem measure_of_conditioned (hu : Measurable U) (hf : Measurable F)
    (hp : MeasurableSet {p : Y × Z | P p.1 p.2}) {C : ℝ≥0∞}
    (h : ∀ᵐ y ∂ν.map U, condDistrib F U ν y {z | P y z} ≤ C) :
    ν {x | P (U x) (F x)} ≤ C := by
  have : IsProbabilityMeasure (ν.map U) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr (by infer_instance)
  change ν ((fun x => (U x,F x)) ⁻¹' {p : Y × Z | P p.1 p.2}) ≤ C
  rw [← Measure.map_apply (hu.prodMk hf) hp,
    ← compProd_map_condDistrib hu.aemeasurable hf.aemeasurable, Measure.compProd_apply hp]
  exact (lintegral_mono_ae (g := fun _ => C) h).trans (by simp)

end Joint

end Mbl.Probability
