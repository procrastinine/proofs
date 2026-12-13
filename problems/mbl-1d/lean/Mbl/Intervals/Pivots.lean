module

public import Mbl.Probability.PowerLaw
public import Mbl.Probability.Concentration
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Conditional probability from ordered projections

A finite family of distinct coordinates is tested in decreasing order
of a prescribed priority. Only the diameters of the projections after
fixing the preceding coordinates are needed. Compact approximation
keeps all events measurable, including the projections used in the
induction. The coordinates may be dependent.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open MeasureTheory Finset Mbl.Probability Function
open scoped ENNReal

namespace Pivots

variable {I J : Type*} [DecidableEq I] {π : J → I} {s : Finset J}
    {C B : Set (I → ℝ)} {g d : J → ℝ}

/-- Two samples agree away from the coordinates indexed by t. -/
def agree (π : J → I) (t : Finset J) (x y : I → ℝ) : Prop :=
  ∀ b ∉ t.image π, x b = y b

/-- Once the coordinates outside t are fixed, the coordinate of
highest remaining priority ranges over a set of diameter at most d. -/
def Widths (π : J → I) (g d : J → ℝ) (s : Finset J) (C : Set (I → ℝ)) : Prop :=
  ∀ t ⊆ s, ∀ i ∈ t, (∀ j ∈ t, g j ≤ g i) →
    ∀ x ∈ C, ∀ y ∈ C, agree π t x y → |x (π i) - y (π i)| ≤ d i

private def cylinder (C : Set (I → ℝ)) (U : Finset I) :=
  {x : I → ℝ | ∃ y ∈ C, ∀ b ∉ U, y b = x b}

variable [Countable I] {P : Measure (I → ℝ)} {q : J → ℝ → ℝ≥0∞}

omit [DecidableEq I] in
private theorem cylinder_measurable (hc : IsCompact C) (U : Finset I) :
    MeasurableSet (cylinder C U) := by
  let f : (I → ℝ) → ({i : I // i ∉ U} → ℝ) := fun x i => x i.val
  have hf : Continuous f := continuous_pi fun i => continuous_apply _
  have he : cylinder C U = f ⁻¹' (f '' C) := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨y,hy,funext fun i => h i i.property⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨y,hy,fun i hi => congrFun h ⟨i,hi⟩⟩
  rw [he]
  exact ((hc.image hf).isClosed.preimage hf).measurableSet

private theorem compact_bound (hc : IsCompact C) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hi : Set.InjOn π s) (hμ : ∀ i ∈ s, ConditionalBound P (π i) (q i))
    (hw : Widths π g d s C) (hB : MeasurableSet B)
    (hfix : ∀ i ∈ s, ∀ x v, update x (π i) v ∈ B → x ∈ B) :
    P (C ∩ B) ≤ (∏ i ∈ s, q i (d i)) * P B := by
  classical
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · rw [prod_empty,one_mul]
      exact measure_mono Set.inter_subset_right
    obtain ⟨i,his,hmax⟩ := s.exists_max_image g hn
    let U := (s.erase i).image π
    let F := cylinder C U
    have hF : MeasurableSet F := cylinder_measurable hc U
    have hes : s.erase i ⊆ s := erase_subset _ _
    have hout : π i ∉ U := by
      intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact (mem_erase.mp hj).1 (hi (hes hj) his he)
    have hstep : P (F ∩ B) ≤ q i (d i) * P B := by
      refine (hμ i his).section_inter hF hB (hfix i his) ?_
      intro x _ ν hν
      refine hν.of_diameter (hd i his) ?_
      rintro a ⟨y,hy,hya⟩ b ⟨z,hz,hzb⟩
      have hall : agree π s y z := by
        intro k hk
        have hku : k ∉ U := fun h => hk (image_subset_image hes h)
        have hki : k ≠ π i := fun h => hk (h ▸ mem_image_of_mem π his)
        rw [hya k hku,hzb k hku,update_of_ne hki,update_of_ne hki]
      have h := hw s (Subset.refl _) i his hmax y hy z hz hall
      rw [hya _ hout,hzb _ hout,update_self,update_self] at h
      exact (le_abs_self _).trans h
    have hsub : C ⊆ F := fun x hx => ⟨x,hx,fun _ _ => rfl⟩
    have hstable : ∀ j ∈ s.erase i, ∀ x v, update x (π j) v ∈ F ∩ B → x ∈ F ∩ B := by
      rintro j hj x v ⟨⟨y,hy,h⟩,hb⟩
      refine ⟨⟨y,hy,fun k hk => ?_⟩,hfix j (hes hj) x v hb⟩
      have hkj : k ≠ π j := fun e => hk (e ▸ mem_image_of_mem π hj)
      rw [h k hk,update_of_ne hkj]
    have hrest := ih _ (erase_ssubset his) (fun j hj => hd j (hes hj)) (hi.mono hes)
      (fun j hj => hμ j (hes hj)) (fun t ht => hw t (Subset.trans ht hes)) (hF.inter hB) hstable
    rw [← Set.inter_assoc,Set.inter_eq_left.mpr hsub] at hrest
    refine hrest.trans ((mul_le_mul_right hstep _).trans_eq ?_)
    rw [← mul_assoc,prod_erase_mul _ _ his]

/-- The probability of a joint test, conditional on any measurable
event left unchanged by resampling each pivot, is bounded by the
product of the corresponding one-coordinate concentration bounds. -/
theorem Widths.bound [IsFiniteMeasure P] (hw : Widths π g d s C) (hc : MeasurableSet C)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hi : Set.InjOn π s)
    (hμ : ∀ i ∈ s, ConditionalBound P (π i) (q i)) (hB : MeasurableSet B)
    (hfix : ∀ i ∈ s, ∀ x v, update x (π i) v ∈ B → x ∈ B) :
    P (C ∩ B) ≤ (∏ i ∈ s, q i (d i)) * P B := by
  by_contra! h
  obtain ⟨K,hK,hcK,hlt⟩ :=
    (hc.inter hB).exists_lt_isCompact_of_ne_top (measure_ne_top P _) h
  have hwK : Widths π g d s K := fun t ht i hi hmax x hx y hy =>
    hw t ht i hi hmax x (hK hx).1 y (hK hy).1
  have hle := compact_bound hcK hd hi hμ hwK hB hfix
  rw [Set.inter_eq_left.mpr (hK.trans Set.inter_subset_right)] at hle
  exact hlt.not_ge hle

end Pivots

end Mbl.Intervals
