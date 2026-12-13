module

public import Mbl.Jacobi.Scales

/-!
# Uniform spacing and flatness bounds for weighted sums

The site response is the weighted sum of eigenvector masses at that
site. We bound both small values and small responses under a conditional
Hölder interval bound, with no assumption on the lower size of a hopping.
The number and magnitude of coefficients can grow with volume so long as
each list has the specified occupation representation and normalization.
-/

@[expose] public section
noncomputable section

open Finset Function MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi

open Probability

/-- The exponent when both tests use the same threshold. -/
def spacingExponent (β s : ℝ) := s * β / (1 + β + 2*s)

/-- A stronger exponent applies to the slope test on its own. -/
def slopeExponent (β s : ℝ) := s * β / (1 + β + s)

variable {n L : ℕ} {C M ρ β s σ w : ℝ}
    {J : Type*} {T : Finset J} {d : J → Fin n → ℝ}
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]

lemma spacingExponent_pos (hs : 0 < s) (hsβ : s < β) : 0 < spacingExponent β s := by
  have hβ := hs.trans hsβ
  unfold spacingExponent
  positivity

lemma slopeExponent_pos (hs : 0 < s) (hsβ : s < β) : 0 < slopeExponent β s := by
  have hβ := hs.trans hsβ
  unfold slopeExponent
  positivity

/-- A finite list of arbitrary shifts and weighted occupation sums. The
entry bound applies only on the event, so unbounded disorder is allowed
with the probability of exceeding the bound added separately. -/
theorem occupation_spacing (A : Chain n)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hC : 0 ≤ C) (hm : (T.card : ℝ) ≤ C ^ n)
    (hσ : 0 < σ) (hd : ∀ t ∈ T, OccupationSum (d t) L)
    (hn : ∀ t ∈ T, ∃ a, σ ≤ |d t a|) (shift : J → ℝ) (hw : 0 < w) :
    μ {x | Failure A M T d shift w w x} ≤
      powerLaw (spacingBase L C M ρ β s ^ n) (spacingExponent β s) (w / σ) := by
  have hb := hs.trans hsβ
  have hp := div_pos hw hσ
  by_cases hw' : w / σ ≤ 1
  · let z := (w / σ) ^ (1 + β + 2*s)⁻¹
    have hz : 0 < z := by unfold z; positivity
    have hz' : z ≤ 1 := Real.rpow_le_one hp.le hw' (by positivity)
    have he : σ * z ^ (1 + β + 2*s) = w := by
      unfold z
      rw [Real.rpow_inv_rpow hp.le (by positivity : 1 + β + 2*s ≠ 0)]
      field_simp
    have hle : w ≤ σ * z ^ (1 + β + s) := by
      exact he.symm.le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hz hz' (by linarith)) hσ.le)
    have h := failure_scaled A hμ hρ hs.le hsβ hβ hM hC hm hσ hd hn shift hz
    rw [he, powerLaw, show z ^ (s * β) = (w / σ) ^ spacingExponent β s by
      unfold z spacingExponent
      rw [← Real.rpow_mul hp.le, div_eq_mul_inv (s*β), mul_comm _ (s*β)]] at h
    refine (measure_mono ?_).trans h
    rintro x ⟨hx, hf⟩
    refine ⟨hx, hf.imp_right ?_⟩
    rintro ⟨t, ht, hh⟩
    exact ⟨t, ht, hh.imp_right fun hg i => (hg i).trans hle⟩
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (spacingBase_ge_one _ hC hM hρ hsβ))
        (Real.one_le_rpow (le_of_not_ge hw') (spacingExponent_pos hs hsβ).le)))

/-- The slope test alone saves one factor in the exponent. -/
theorem occupation_flatness (A : Chain n)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hC : 0 ≤ C) (hm : (T.card : ℝ) ≤ C ^ n)
    (hσ : 0 < σ) (hd : ∀ t ∈ T, OccupationSum (d t) L)
    (hn : ∀ t ∈ T, ∃ a, σ ≤ |d t a|) (hw : 0 < w) :
    μ {x | Bounded (A.sample x) M ∧
      ∃ t ∈ T, ∀ i : Fin n, |(A.sample x).modes.gradient (d t) (site i)| ≤ w} ≤
      powerLaw (spacingBase L C M ρ β s ^ n) (slopeExponent β s) (w / σ) := by
  have hb := hs.trans hsβ
  have hp := div_pos hw hσ
  let z := (w / σ) ^ (1 + β + s)⁻¹
  have hz : 0 < z := by unfold z; positivity
  have he : σ * z ^ (1 + β + s) = w := by
    unfold z
    rw [Real.rpow_inv_rpow hp.le (by positivity : 1 + β + s ≠ 0)]
    field_simp
  have h := failure_scaled A hμ hρ hs.le hsβ hβ hM hC hm hσ hd hn (fun _ => 0) hz
  rw [he, powerLaw, show z ^ (s * β) = (w / σ) ^ slopeExponent β s by
    unfold z slopeExponent
    rw [← Real.rpow_mul hp.le, div_eq_mul_inv (s*β), mul_comm _ (s*β)]] at h
  refine (measure_mono ?_).trans h
  rintro x ⟨hx, t, ht, hg⟩
  exact ⟨hx, Or.inr ⟨t, ht, Or.inr hg⟩⟩

/-- All nonzero integer coefficient vectors of a given height. -/
def integerTests (K n : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n => Icc (-(K : ℤ)) K).erase 0

lemma mem_integerTests {K : ℕ} {t : Fin n → ℤ} :
    t ∈ integerTests K n ↔ t ≠ 0 ∧ ∀ a, |t a| ≤ K := by
  simp only [integerTests, mem_erase, Fintype.mem_piFinset, mem_Icc, abs_le]

lemma integerTests_card (K n : ℕ) :
    ((integerTests K n).card : ℝ) ≤ (2 * (K : ℝ) + 1) ^ n := by
  have h : (integerTests K n).card ≤
      (Fintype.piFinset fun _ : Fin n => Icc (-(K : ℤ)) K).card := card_erase_le
  rw [Fintype.card_piFinset_const, Int.card_Icc,
    show ((K : ℤ) + 1 - -K).toNat = 2*K + 1 by omega] at h
  exact_mod_cast h

/-- All signed sums of bounded height at once, with an independent
target for every sum. -/
theorem integer_spacing (A : Chain n)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (K : ℕ) (shift : (Fin n → ℤ) → ℝ) (hw : 0 < w) :
    μ {x | Failure A M (integerTests K n) (fun t a => (t a : ℝ)) shift w w x} ≤
      powerLaw (spacingBase (Nat.log 2 (2*K) + 2) (2 * (K : ℝ) + 1) M ρ β s ^ n)
        (spacingExponent β s) w := by
  have hd (t : Fin n → ℤ) (ht : t ∈ integerTests K n) :=
    OccupationSum.of_int t (mem_integerTests.mp ht).2
  have hn (t : Fin n → ℤ) (ht : t ∈ integerTests K n) :
      ∃ a, (1 : ℝ) ≤ |(t a : ℝ)| := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp (mem_integerTests.mp ht).1
    exact ⟨a, by exact_mod_cast Int.one_le_abs ha⟩
  simpa only [div_one] using occupation_spacing A hμ hρ hs hsβ hβ hM
    (by positivity) (integerTests_card K n) zero_lt_one hd hn shift hw

end Mbl.Jacobi
