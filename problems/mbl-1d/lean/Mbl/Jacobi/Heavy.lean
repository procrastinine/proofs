module

public import Mbl.Jacobi.Cofactor
public import Mbl.Jacobi.Averaging

/-!
# Small cofactors at eigenvalues with substantial local mass

A normalized eigenvector places at least 1/N of its mass on some site in
a system of N sites. Fix that site and vary its field. The rank-one
comparison pulls a bound on a polynomial sublevel length back to an
interval estimate on the field. This treats repeated eigenvalues without
any branch selection.
-/

@[expose] public section
noncomputable section

open Finset Function MeasureTheory Matrix
open scoped ENNReal

namespace Mbl.Jacobi

open Probability

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An eigenvalue with a small cofactor and at least the average mass on
site i. -/
def HeavyLevel (A : Matrix I I ℝ) (i : I) (M δ : ℝ) (x : I → ℝ) : Prop :=
  ∃ (e : ℝ) (u : I → ℝ), e ∈ Set.Icc (-M) M ∧ |deletion A i x e| ≤ δ ∧
    (∑ j, u j ^ 2) = 1 ∧ 1 ≤ Fintype.card I * u i ^ 2 ∧
    (A + diagonal x) *ᵥ u = e • u

lemma measurableSet_heavyLevel (A : Matrix I I ℝ) (i : I) (M δ : ℝ) :
    MeasurableSet {x | HeavyLevel A i M δ x} := by
  let W := (I → ℝ) × ℝ × (I → ℝ)
  let E : Set W := {p |
    p.2.1 ∈ Set.Icc (-M) M ∧ |deletion A i p.1 p.2.1| ≤ δ ∧
    (∑ j, p.2.2 j ^ 2) = 1 ∧ (1 : ℝ) ≤ Fintype.card I * p.2.2 i ^ 2 ∧
    (A + diagonal p.1) *ᵥ p.2.2 = p.2.1 • p.2.2}
  have hm : IsClosed E := by
    refine (isClosed_Icc.preimage continuous_snd.fst).and
      ((isClosed_le ((continuous_abs.comp (continuous_deletion A i)).comp
        (continuous_fst.prodMk continuous_snd.fst)) continuous_const).and
      ((isClosed_eq ?_ continuous_const).and ((isClosed_le continuous_const ?_).and
        (isClosed_eq ?_ ?_))))
    all_goals fun_prop
  have he : {x | HeavyLevel A i M δ x} = Prod.fst '' E := by
    ext x
    constructor
    · rintro ⟨e, u, h⟩
      exact ⟨⟨x, e, u⟩, h, rfl⟩
    · rintro ⟨⟨_, e, u⟩, h, rfl⟩
      exact ⟨e, u, h⟩
  have hs := IsSigmaCompact.image continuous_fst
    (isSigmaCompact_univ.of_isClosed_subset hm (Set.subset_univ E))
  obtain ⟨K, hK, hu⟩ := hs
  rw [he, ← hu]
  exact MeasurableSet.iUnion fun m => (hK m).measurableSet

/-- The one-coordinate price in the cofactor bound. -/
def siteCost (N : ℕ) (ρ β : ℝ) := (2 * (N : ℝ) + 1) * ρ * (2 * (N : ℝ)) ^ β

variable {A : Matrix I I ℝ} {ρ β s M δ τ : ℝ}

/-- A uniform field section bound in terms of the spectral sublevel
length for the fixed remaining fields. -/
theorem heavyLevel_section (hA : A.IsHermitian) (i : I) (x : I → ℝ)
    (hδ : 0 < δ) (hτ : 0 < τ)
    {ν : Measure ℝ} (hν : IntervalBound ν (powerLaw ρ β)) :
    ν (update x i ⁻¹' {y | HeavyLevel A i M δ y}) ≤
      ENNReal.ofReal (siteCost (Fintype.card I) ρ β *
        (sublevelLength (deletedPolynomial (A + diagonal x) i) M (2 * δ) + τ) ^ β) := by
  let E := update x i ⁻¹' {y | HeavyLevel A i M δ y}
  let p := deletedPolynomial (A + diagonal x) i
  have h (t : E) : HeavyLevel A i M δ (update x i t.val) := t.property
  unfold HeavyLevel at h
  choose e u hu using h
  have hp (t : E) : |p.eval (e t)| < 2 * δ := by
    have hh := (hu t).2.1
    rw [deletion_update] at hh
    unfold p
    rw [deletedPolynomial_eval]
    exact hh.trans_lt (by linarith)
  have hc : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have he (t w : E) : |t.val - w.val| ≤ Fintype.card I * |e t - e w| :=
    rank_one_distance hA x i (hu t).2.2.2.2 (hu w).2.2.2.2
      (hu t).2.2.1 (hu w).2.2.1 (hu t).2.2.2.1 (hu w).2.2.2.1
  refine (sublevel_measure e (fun t => (hu t).1) hp hc hτ he hν).trans ?_
  have hcard : (2 * p.natDegree + 1 : ℝ≥0∞) ≤ 2 * Fintype.card I + 1 := by
    gcongr
    exact deletedPolynomial_degree _ _
  push_cast
  refine (mul_le_mul_left hcard _).trans_eq ?_
  let l := sublevelLength p M (2 * δ)
  have hl : 0 ≤ l := sublevelLength_nonneg _ _ _
  change (2 * (Fintype.card I : ℝ≥0∞) + 1) * powerLaw ρ β (2 * (Fintype.card I * (l + τ))) =
    ENNReal.ofReal (siteCost (Fintype.card I) ρ β * (l + τ) ^ β)
  rw [show 2 * (Fintype.card I : ℝ≥0∞) + 1 =
        ENNReal.ofReal (2 * (Fintype.card I : ℝ) + 1) by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity)]
          simp, powerLaw, ← ENNReal.ofReal_mul (by positivity)]
  rw [← mul_assoc 2 (Fintype.card I : ℝ), Real.mul_rpow (by positivity) (by positivity)]
  unfold siteCost
  congr 1
  ring

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- The exponent of the fixed-energy deletion estimate is multiplied by β
on pulling the bound back from energy to field. -/
theorem heavyLevel_measure (hA : A.IsHermitian)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β)) (hρ : 0 ≤ ρ)
    (hs : 0 ≤ s) (hsβ : s < β) (hβ : β ≤ 1) (i : I) (hM : 0 ≤ M) (hδ : 0 < δ) :
    μ {x | HeavyLevel A i M δ x} ≤
      ENNReal.ofReal (siteCost (Fintype.card I) ρ β * (1 + 2 * M) *
        (tailCost ρ β s ^ Fintype.card I * (2 * δ) ^ s) ^ β) := by
  have hc := zero_lt_one.trans_le (one_le_tailCost hρ hsβ)
  have hp : 0 < tailCost ρ β s ^ Fintype.card I * (2 * δ) ^ s := by positivity
  refine length_to_probability (hμ i) hp hM (by unfold siteCost; positivity) hβ
    (L := fun x => sublevelLength (deletedPolynomial (A + diagonal x) i) M (2 * δ))
    (fun _ => sublevelLength_nonneg _ _ _) (expected_length A hμ hρ hs hsβ i hM (by positivity))
    (measurableSet_heavyLevel _ _ _ _) ?_
  exact fun x _ hν => heavyLevel_section hA i x hδ hp hν

end Mbl.Jacobi
