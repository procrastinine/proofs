module

public import Mbl.Intervals.Joint
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The independent uniform longitudinal fields

Finite and infinite chains are defined on the same product probability
space. Resampling a single coordinate gives the conditional concentration
estimate used for local energy denominators.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open MeasureTheory ProbabilityTheory Finset Mbl.Probability Function
open scoped ENNReal

/-- Lebesgue probability measure on [-1,1]. -/
def singleField : Measure ℝ :=
  ENNReal.ofReal (1/2) • (volume.restrict (Set.Icc (-1 : ℝ) 1))

instance : IsProbabilityMeasure singleField where
  measure_univ := by
    rw [singleField, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
      smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

/-- A single sample supplies the fields in every finite volume. -/
def disorder : Measure (ℤ → ℝ) := Measure.infinitePi fun _ => singleField

instance : IsProbabilityMeasure disorder := by unfold disorder; infer_instance

theorem fields_independent : iIndep Mbl.Intervals.field disorder :=
  (iIndepFun_infinitePi (P := fun _ : ℤ => singleField)
    (X := fun _ x => x) (fun _ => measurable_id)).iIndep

theorem fields_bounded : ∀ᵐ ω ∂disorder, ∀ i, |ω i| ≤ 1 := by
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  have he : {ω : ℤ → ℝ | ¬ |ω i| ≤ 1} =
      (fun ω : ℤ → ℝ => ω i) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ := by
    ext ω
    simp [abs_le]
  rw [he, disorder, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl,
    Measure.infinitePi_map_eval, singleField, smul_apply,
    Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty, smul_zero]

/-- Translating the disorder by k sites preserves its joint law. -/
def shift (k : ℤ) (ω : ℤ → ℝ) (i : ℤ) : ℝ := ω (k + i)

theorem shift_preserving (k : ℤ) : MeasurePreserving (shift k) disorder disorder := by
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (k+i)), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℤ => singleField) (f := fun i => k+i) (add_right_injective k)

theorem singleField_concentration : IntervalBound singleField (powerLaw (1/2) 1) := by
  intro x y _
  rw [singleField, smul_apply, smul_eq_mul, powerLaw, Real.rpow_one,
    ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul_right (Measure.restrict_le_self _ |>.trans_eq Real.volume_Icc) _

/-- Replacing one field by an independent copy leaves an infinite product
measure unchanged. We check the equality on finite rectangles. -/
theorem update_preserving {I : Type*} [DecidableEq I] (μ : I → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : I) :
    MeasurePreserving (fun z : (I → ℝ) × ℝ => update z.1 i z.2)
      ((Measure.infinitePi μ).prod (μ i)) (Measure.infinitePi μ) := by
  let F := fun z : (I → ℝ) × ℝ => update z.1 i z.2
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · subst j
      simpa only [F, update_self] using (measurable_snd : Measurable (Prod.snd (α := I → ℝ) (β := ℝ)))
    · simp only [F, update_of_ne h]
      exact (measurable_pi_apply _).comp measurable_fst
  refine ⟨hF, Measure.eq_infinitePi μ (fun s t ht => ?_)⟩
  rw [Measure.map_apply hF (.pi s.countable_toSet fun i _ => ht i)]
  by_cases h : i ∈ s
  · have he : F ⁻¹' (Set.pi (↑s : Set I) t) =
        Set.pi (↑(s.erase i) : Set I) t ×ˢ t i := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, mem_coe, mem_erase, F]
      constructor
      · intro hz
        refine ⟨fun j hj => ?_, by simpa using hz i h⟩
        simpa only [update_of_ne hj.1] using hz j hj.2
      · intro hz j hj
        by_cases he : j = i
        · subst j
          simpa using hz.2
        · rw [update_of_ne he]
          exact hz.1 _ ⟨he, hj⟩
    rw [he, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i),
      Finset.prod_erase_mul _ _ h]
  · have he : F ⁻¹' (Set.pi (↑s : Set I) t) = Set.pi (↑s : Set I) t ×ˢ Set.univ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, mem_coe, F, Set.mem_univ, and_true]
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    rw [he, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i), measure_univ, mul_one]

theorem conditional_field (i : ℤ) : ConditionalBound disorder i (powerLaw (1/2) 1) := by
  refine ⟨fun _ => singleField, Filter.Eventually.of_forall fun _ => singleField_concentration, ?_⟩
  intro S hS
  have hh := update_preserving (fun _ : ℤ => singleField) i
  change Measure.infinitePi (fun _ : ℤ => singleField) S = _
  conv_lhs => rw [← hh.map_eq]
  rw [Measure.map_apply hh.measurable hS, Measure.prod_apply (hS.preimage hh.measurable)]
  rfl

end Mbl.Heisenberg
