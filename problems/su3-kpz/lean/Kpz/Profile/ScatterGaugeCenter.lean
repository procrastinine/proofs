import Kpz.Profile.ScatterGaugeCounting

/-!
# Cancellation of a spin occurring only once

A multilinear test of independent centred spins has zero expectation
whenever one of the spin labels occurs in just one slot. The test can
involve repeated labels in all the other slots.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace Kpz.Profile.Gauge

variable {α ι Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {X : ι → Ω → E} {b : ι → ℝ}

structure Spins (μ : Measure Ω) (X : ι → Ω → E) (b : ι → ℝ) : Prop where
  measurable : ∀ i, Measurable (X i)
  centered : ∀ i, ∫ z, X i z ∂μ = 0
  bound : ∀ i z, ‖X i z‖ ≤ b i
  independent : iIndepFun X μ

omit [CompleteSpace E] in
lemma Spins.integrable (h : Spins μ X b) (i : ι) : Integrable (X i) μ :=
  (integrable_const (b i)).mono' (h.measurable i).aestronglyMeasurable
    (.of_forall fun z => h.bound i z)

variable [Fintype ι]

omit [IsProbabilityMeasure μ] [CompleteSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Fintype ι] in
lemma Spins.without (h : Spins μ X b) (i : ι) :
    IndepFun (fun z (j : {j // j ≠ i}) => X j z) (X i) μ := by
  have hp := h.independent.indepFun_set ({i}ᶜ) {i} disjoint_compl_left h.measurable
  exact hp.comp measurable_id (measurable_pi_apply ⟨i,rfl⟩)

variable [DecidableEq α]

theorem Spins.vanish (h : Spins μ X b) {f : α → ι} (hf : Single f)
    (W : (α → E) → ℝ) (hw : Continuous W)
    (hl : ∀ a x, ∃ T : E →L[ℝ] ℝ, ∀ z, W (Function.update x a z) = T z) :
    (∫ z, W (fun a => X (f a) z) ∂μ) = 0 := by
  classical
  obtain ⟨a,ha⟩ := hf
  let Y := fun z (j : {j // j ≠ f a}) => X j z
  let A := fun (y : {j // j ≠ f a} → E) (i : α) =>
    if e : f i = f a then (0 : E) else y ⟨f i,e⟩
  let H := fun p : ({j // j ≠ f a} → E) × E => W (Function.update (A p.1) a p.2)
  have hc : Continuous H := by
    refine hw.comp (continuous_pi fun i => ?_)
    by_cases hi : i = a
    · subst i
      simpa using (continuous_snd (X := ({j // j ≠ f a} → E)) (Y := E))
    · simp only [Function.update_of_ne hi,A,dite_eq_right (show f i ≠ f a from fun e => hi (ha i e))]
      exact (continuous_apply _).comp continuous_fst
  have hy : Measurable Y := measurable_pi_iff.mpr (fun j => h.measurable j)
  have he : (fun z => W (fun i => X (f i) z)) =
      (fun z => H (Y z,X (f a) z)) := by
    funext z
    apply congrArg W
    ext i
    by_cases hi : i = a
    · simp [hi]
    · simp [Function.update_of_ne hi,A,Y,show f i ≠ f a from fun e => hi (ha i e)]
  rw [he,← integral_map (hy.prodMk (h.measurable _)).aemeasurable hc.aestronglyMeasurable,
    (h.without (f a)).map_prod_eq_prod_map_map hy.aemeasurable (h.measurable _).aemeasurable]
  by_cases hi : Integrable H ((μ.map Y).prod (μ.map (X (f a))))
  · rw [integral_prod _ hi]
    have hz (y : {j // j ≠ f a} → E) : ∫ x, H (y,x) ∂μ.map (X (f a)) = 0 := by
      obtain ⟨T,hT⟩ := hl a (A y)
      simp only [H,hT]
      rw [integral_map (h.measurable _).aemeasurable T.continuous.aestronglyMeasurable,
        T.integral_comp_comm (h.integrable _),h.centered,map_zero]
    simp_rw [hz]
    simp
  · exact integral_undef hi

end Kpz.Profile.Gauge
