module

public import Mbl.Jacobi.Deletion
public import Mbl.Jacobi.Sublevel

/-!
# Averaging the length of the deletion sublevel set

Fubini's theorem lets the fixed-energy determinant estimate control the
expected length. For a conditional field law of exponent β at most one, a
linear majorant of the β power converts this expectation to a probability
estimate. This argument only uses the resampling identity for measurable
events.
-/

@[expose] public section
noncomputable section

open Finset Function MeasureTheory Matrix
open scoped ENNReal

namespace Mbl.Jacobi

open Probability

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
  {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {ρ β s M δ : ℝ}

lemma continuous_deletion (i : I) :
    Continuous (fun p : (I → ℝ) × ℝ => deletion A i p.1 p.2) := by
  have hc : Continuous (fun p : (I → ℝ) × ℝ => Matrix.scalar I p.2) := by
    simp only [Matrix.scalar_apply]
    exact (continuous_pi fun _ => continuous_snd).matrix_diagonal
  exact (hc.sub (continuous_const.add continuous_fst.matrix_diagonal)).matrix_adjugate.matrix_elem i i

/-- Expected length of the energies in a bounded window with a small
principal cofactor. -/
theorem expected_length (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β) (i : I) (hM : 0 ≤ M) (hδ : 0 < δ) :
    (∫⁻ x, ENNReal.ofReal (sublevelLength (deletedPolynomial (A + diagonal x) i) M δ) ∂μ) ≤
      ENNReal.ofReal (2 * M * (tailCost ρ β s ^ Fintype.card I * δ ^ s)) := by
  let E := {p : (I → ℝ) × ℝ | p.2 ∈ Set.Icc (-M) M ∧ |deletion A i p.1 p.2| ≤ δ}
  have hm : MeasurableSet E :=
    (measurable_snd measurableSet_Icc).inter
      (measurableSet_le (continuous_abs.comp (continuous_deletion A i)).measurable measurable_const)
  have he (x : I → ℝ) :
      ENNReal.ofReal (sublevelLength (deletedPolynomial (A + diagonal x) i) M δ) =
        volume (Prod.mk x ⁻¹' E) := by
    simp only [sublevelLength, deletedPolynomial_eval, Measure.real]
    rw [ENNReal.ofReal_toReal]
    · rfl
    · exact measure_ne_top_of_subset (fun _ h => h.1) measure_Icc_lt_top.ne
  let q := powerLaw (tailCost ρ β s ^ Fintype.card I) s δ
  simp_rw [he]
  rw [← Measure.prod_apply hm, Measure.prod_apply_symm hm]
  have hb (z : ℝ) :
      μ ((fun x => (x, z)) ⁻¹' E) ≤ (Set.Icc (-M) M).indicator (fun _ => q) z := by
    by_cases hz : z ∈ Set.Icc (-M) M
    · rw [Set.indicator_of_mem hz]
      refine le_trans (measure_mono ?_) (deletion_tail A hμ hρ hs hsβ i z δ hδ)
      exact fun _ h => h.2
    · have h' : (fun x => (x, z)) ⁻¹' E = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h => hz h.1
      simp [h']
  refine (lintegral_mono hb).trans_eq ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
    mul_comm q, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * M)]
  rfl

private lemma power_majorant {a τ K : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hK : 0 ≤ K) (hβ : β ≤ 1) :
    ENNReal.ofReal (K * (a + τ) ^ β) ≤
      ENNReal.ofReal (K * τ ^ β) + ENNReal.ofReal (K * τ ^ β / τ) * ENNReal.ofReal a := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : 1 ≤ (a + τ) / τ := (one_le_div hτ).mpr (le_add_of_nonneg_left ha)
  have hp := Real.rpow_le_self_of_one_le h hβ
  rw [Real.div_rpow (by positivity) hτ.le] at hp
  have h' := (div_le_iff₀ (by positivity : 0 < τ ^ β)).mp hp
  refine (mul_le_mul_of_nonneg_left h' hK).trans_eq ?_
  field_simp
  ring

omit [Fintype I] in
/-- Average a field-section estimate depending on a nonnegative length
whose expected value is at most 2 M τ. -/
theorem length_to_probability {i : I} (hi : ConditionalBound μ i (powerLaw ρ β))
    {τ K : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hβ : β ≤ 1)
    {L : (I → ℝ) → ℝ} (hL : ∀ x, 0 ≤ L x)
    (he : (∫⁻ x, ENNReal.ofReal (L x) ∂μ) ≤ ENNReal.ofReal (2 * M * τ))
    {E : Set (I → ℝ)} (hm : MeasurableSet E)
    (hb : ∀ x (ν : Measure ℝ), IntervalBound ν (powerLaw ρ β) →
      ν (update x i ⁻¹' E) ≤ ENNReal.ofReal (K * (L x + τ) ^ β)) :
    μ E ≤ ENNReal.ofReal (K * (1 + 2 * M) * τ ^ β) := by
  obtain ⟨ν, hν, hid⟩ := hi
  rw [hid E hm]
  have h := hν.mono fun x hx =>
    (hb x (ν x) hx).trans (power_majorant (hL x) hτ hK hβ)
  refine (lintegral_mono_ae h).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add le_rfl (mul_le_mul_right he _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp

end Mbl.Jacobi
