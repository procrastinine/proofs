module

public import Mbl.Intervals.Pivots

/-!
# Weighted inverse bounds on subsets of successful samples

A pairwise estimate on the row of largest weighted displacement gives
the inverse estimate after any coordinates are fixed. Testing small
values of the output rows then constrains a coordinate of largest
weighted threshold. In particular the weights cancel from the final
probability estimate.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open MeasureTheory Finset Mbl.Probability Function
open scoped ENNReal

namespace Pivots

variable {I J : Type*} [DecidableEq I] {π : J → I} {s : Finset J}
    {D : Set (I → ℝ)} {w u : J → ℝ} {G : J → (I → ℝ) → ℝ} {K : ℝ}

/-- For every nonempty sublist, the weighted supremum of the input
differences is at most K times the corresponding output supremum. -/
def InverseOn (π : J → I) (w : J → ℝ) (G : J → (I → ℝ) → ℝ)
    (K : ℝ) (s : Finset J) (D : Set (I → ℝ)) : Prop :=
  ∀ t ⊆ s, ∀ x ∈ D, ∀ y ∈ D, agree π t x y → ∀ i ∈ t, ∃ j ∈ t,
    w i * |x (π i) - y (π i)| ≤ K * (w j * |G j x - G j y|)

/-- It suffices to control the deviation from a diagonal map on one
maximally displaced row. The slope is at least 2/K and the error at
most 1/K times the input difference on this row. No information is
needed on samples outside D. -/
def Dominance (π : J → I) (w : J → ℝ) (G : J → (I → ℝ) → ℝ)
    (K : ℝ) (s : Finset J) (D : Set (I → ℝ)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, agree π s x y → ∀ i ∈ s,
    (∀ j ∈ s, w j * |x (π j) - y (π j)| ≤ w i * |x (π i) - y (π i)|) →
    ∃ d : ℝ, 2 ≤ K * |d| ∧
      K * |G i x - G i y - d * (x (π i) - y (π i))| ≤ |x (π i) - y (π i)|

private theorem scalar {a b d K : ℝ} (hK : 0 ≤ K) (hd : 2 ≤ K * |d|)
    (he : K * |b - d * a| ≤ |a|) : |a| ≤ K * |b| := by
  have ht := abs_sub_abs_le_abs_sub (d*a) b
  rw [abs_sub_comm,abs_mul] at ht
  linarith [mul_le_mul_of_nonneg_right hd (abs_nonneg a), mul_le_mul_of_nonneg_left ht hK]

/-- Restricting to any sublist leaves the omitted displacements zero,
so the same constant suffices after the restriction. -/
theorem Dominance.inverse (h : Dominance π w G K s D) (hi : Set.InjOn π s)
    (hw : ∀ i ∈ s, 0 < w i) (hK : 0 ≤ K) : InverseOn π w G K s D := by
  intro t ht x hx y hy ha i hit
  obtain ⟨j,hjt,hm⟩ := t.exists_max_image (fun k => w k * |x (π k) - y (π k)|) ⟨i,hit⟩
  have hag : agree π s x y := fun b hb => ha b (fun h => hb (image_subset_image ht h))
  have hmax : ∀ k ∈ s, w k * |x (π k) - y (π k)| ≤ w j * |x (π j) - y (π j)| := by
    intro k hk
    by_cases hkt : k ∈ t
    · exact hm k hkt
    have hout : π k ∉ t.image π := by
      intro hmem
      obtain ⟨r,hr,he⟩ := mem_image.mp hmem
      exact hkt ((hi (ht hr) hk he) ▸ hr)
    rw [ha _ hout,sub_self,abs_zero,mul_zero]
    exact mul_nonneg (hw _ (ht hjt)).le (abs_nonneg _)
  obtain ⟨d,hd,he⟩ := h x hx y hy hag j (ht hjt) hmax
  refine ⟨j,hjt,(hm i hit).trans ?_⟩
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (scalar hK hd he) (hw _ (ht hjt)).le

/-- Order the remaining coordinates by weighted threshold, using the
inverse inequality for each successive section. -/
theorem InverseOn.widths (h : InverseOn π w G K s D) (hw : ∀ i ∈ s, 0 < w i)
    (hK : 0 ≤ K) (u : J → ℝ) :
    Widths π (fun i => w i * u i) (fun i => 2*K*u i) s
      (D ∩ ⋂ i ∈ s, {x | |G i x| ≤ u i}) := by
  intro t ht i hi hm x hx y hy ha
  obtain ⟨j,hj,hb⟩ := h t ht x hx.1 y hy.1 ha i hi
  have hjx : |G j x| ≤ u j := Set.mem_iInter₂.mp hx.2 j (ht hj)
  have hjy : |G j y| ≤ u j := Set.mem_iInter₂.mp hy.2 j (ht hj)
  have hd := (abs_sub _ _).trans (add_le_add hjx hjy)
  apply (mul_le_mul_iff_right₀ (hw i (ht hi))).mp
  refine hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd (hw j (ht hj)).le) hK |>.trans ?_)
  linarith [mul_le_mul_of_nonneg_left (hm j hj) hK]

variable [Countable I] [Countable J] {P : Measure (I → ℝ)} [IsFiniteMeasure P]
    {ρ β : ℝ} {B : Set (I → ℝ)}

/-- On one choice of pivots and one domain of the inverse bound, each
row contributes exactly the one-site concentration cost at radius
2 K u. The bound remains valid relative to arbitrary exterior events. -/
theorem InverseOn.probability (h : InverseOn π w G K s D)
    (hi : Set.InjOn π s) (hw : ∀ i ∈ s, 0 < w i) (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hμ : ∀ i ∈ s, ConditionalBound P (π i) (powerLaw ρ β))
    (hD : MeasurableSet D) (hG : ∀ i ∈ s, Measurable (G i))
    (hu : ∀ i ∈ s, 0 ≤ u i) (hB : MeasurableSet B)
    (hfix : ∀ i ∈ s, ∀ x v, update x (π i) v ∈ B → x ∈ B) :
    P.real ((D ∩ ⋂ i ∈ s, {x | |G i x| ≤ u i}) ∩ B) ≤
      ((ρ * (2*K)^β)^s.card * ∏ i ∈ s, (u i)^β) * P.real B := by
  have hm : MeasurableSet (D ∩ ⋂ i ∈ s, {x | |G i x| ≤ u i}) :=
    hD.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      measurableSet_le (continuous_abs.measurable.comp (hG i hi)) measurable_const)
  have hd : ∀ i ∈ s, 0 ≤ 2*K*u i := fun i hi => mul_nonneg (by positivity) (hu _ hi)
  have hbound := (h.widths hw hK u).bound (q := fun _ => powerLaw ρ β) hm hd hi hμ hB hfix
  have hp := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top) (measure_ne_top P B)) hbound
  rw [ENNReal.toReal_mul,ENNReal.toReal_prod] at hp
  rw [measureReal_def,measureReal_def]
  apply hp.trans_eq
  congr 1
  rw [← prod_const,← prod_mul_distrib]
  refine prod_congr rfl fun i hmem => ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg hρ (Real.rpow_nonneg (hd i hmem) _)),
    Real.mul_rpow (show 0 ≤ 2*K by positivity) (hu i hmem),mul_assoc]

end Pivots

end Mbl.Intervals
