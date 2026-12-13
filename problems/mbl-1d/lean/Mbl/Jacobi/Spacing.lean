module

public import Mbl.Jacobi.Derivatives
public import Mbl.Jacobi.Uniform

/-!
# Spacing of signed and weighted sums of a Jacobi spectrum

There are two separate scales. A small energy difference costs a power
of the threshold approaching β²/(1+3β), and simultaneous smallness of
all field derivatives costs a power approaching β²/(1+2β). The same
bound applies to an exponentially large list of sums with arbitrary
real target values. Neither independence of the fields nor a lower
bound on any hopping is required.
-/

@[expose] public section
noncomputable section

open Finset Function Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi

open Probability

variable {n : ℕ} (A : Chain n)

namespace Chain

/-- A sum of one-particle eigenvalues labelled in a fixed order. -/
def sumLevels (d x : Fin n → ℝ) := energySum A.hopping_hermitian x d

lemma sumLevels_eq (d x : Fin n → ℝ) :
    A.sumLevels d x = (A.sample x).modes.energy d := by
  unfold sumLevels energySum Modes.energy
  rw [A.sample_levels]

lemma sampled_entry (x : Fin n → ℝ) :
    (sampledBasis A.hopping_hermitian x).entry = (A.sample x).modes.column := by
  have he {B C : Matrix (Fin n) (Fin n) ℝ} (hb : B.IsHermitian) (hc : C.IsHermitian)
      (h : B = C) : (Localization.spectral hb).entry = (Localization.spectral hc).entry := by
    subst C
    rfl
  unfold sampledBasis Localization.modeBasis
  rw [← he (A.sample x).hermitian (A.hopping_hermitian.add (isHermitian_diagonal x))
    (A.matrix_sample x)]
  ext a i
  exact (extend_site ((A.sample x).basis a).ofLp i).symm

/-- The first response is the derivative of the actual energy sum. -/
theorem hasDerivAt_sumLevels (d x : Fin n → ℝ) (i : Fin n)
    (hs : Injective (levels A.hopping_hermitian x)) :
    HasDerivAt (fun t => A.sumLevels d (update x i t))
      ((A.sample x).modes.gradient d (site i)) (x i) := by
  have h := hasDerivAt_energySum A.hopping_hermitian x d i hs
  rw [A.sampled_entry] at h
  exact h

/-- The second response in the resolvent calculation is an ordinary
mixed second derivative. -/
theorem hasDerivAt_gradient (d x : Fin n → ℝ) (i j : Fin n)
    (hs : Injective (levels A.hopping_hermitian x)) :
    HasDerivAt (fun t => fieldDerivative (A.sumLevels d) j (update x i t))
      ((A.sample x).modes.hessian d (site i) (site j)) (x i) := by
  have h := hasDerivAt_fieldDerivative A.hopping_hermitian x d i j hs
  rw [A.sampled_entry, ← A.sample_levels] at h
  rw [← (A.sample x).modes.mixed_eq]
  exact h

end Chain

variable {J : Type*} {T : Finset J} {d : J → Fin n → ℝ}
    {M C ρ β s σ z w r : ℝ} {L : ℕ}
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]

/-- A multiple level, or a member of the specified list that is close
to its target or has uniformly small first derivatives. -/
def BadCombination (T : Finset J) (d : J → Fin n → ℝ) (c : J → ℝ) (w r : ℝ)
    (x : Fin n → ℝ) : Prop :=
  ¬Injective (levels A.hopping_hermitian x) ∨
    ∃ t ∈ T, |A.sumLevels (d t) x - c t| ≤ w ∨
      ∀ i, |fieldDerivative (A.sumLevels (d t)) i x| ≤ r

lemma badCombination_subset {x : Fin n → ℝ} {c : J → ℝ}
    (hx : Bounded (A.sample x) M) (hf : BadCombination A T d c w r x) :
    Failure A M T d c w r x := by
  refine ⟨hx, ?_⟩
  rw [A.sample_levels]
  by_cases hs : Injective (levels A.hopping_hermitian x)
  · obtain ⟨t, ht, h⟩ := hf.resolve_left (not_not.mpr hs)
    refine Or.inr ⟨t, ht, h.imp ?_ ?_⟩
    · rw [A.sumLevels_eq]
      exact id
    · intro hg i
      have hi := hg i
      rw [fieldDerivative, (A.hasDerivAt_sumLevels (d t) x i hs).deriv] at hi
      exact hi
  · exact Or.inl hs

omit [IsProbabilityMeasure μ] in
lemma badCombination_measure (hbound : ∀ᵐ x ∂μ, Bounded (A.sample x) M)
    (T : Finset J) (d : J → Fin n → ℝ) (c : J → ℝ) (w r : ℝ) :
    μ {x | BadCombination A T d c w r x} ≤ μ {x | Failure A M T d c w r x} := by
  apply measure_mono_ae
  exact hbound.mono fun _ hx hf => badCombination_subset A hx hf

/-- The two optimized scales, simultaneously. Given any σ > 0,
each test vector must have at least one entry of magnitude ≥ σ.
Each vector uses at most L overlapping subsets with real weights.
Both the subsets and the weights may differ between tests. -/
theorem jacobi_spacing_scaled
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hbound : ∀ᵐ x ∂μ, Bounded (A.sample x) M)
    (hC : 0 ≤ C) (hm : (T.card : ℝ) ≤ C ^ n)
    (hσ : 0 < σ) (hd : ∀ t ∈ T, OccupationSum (d t) L)
    (hn : ∀ t ∈ T, ∃ a, σ ≤ |d t a|) (shift : J → ℝ) (hz : 0 < z) :
    μ {x | BadCombination A T d shift (σ * z ^ (1 + β + 2*s)) (σ * z ^ (1 + β + s)) x} ≤
      powerLaw (spacingBase L C M ρ β s ^ n) (s * β) z :=
  (badCombination_measure A hbound _ _ _ _ _).trans
    (failure_scaled A hμ hρ hs.le hsβ hβ hM hC hm hσ hd hn shift hz)

/-- A common threshold for both tests. -/
theorem jacobi_spacing
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hbound : ∀ᵐ x ∂μ, Bounded (A.sample x) M)
    (hC : 0 ≤ C) (hm : (T.card : ℝ) ≤ C ^ n)
    (hσ : 0 < σ) (hd : ∀ t ∈ T, OccupationSum (d t) L)
    (hn : ∀ t ∈ T, ∃ a, σ ≤ |d t a|) (shift : J → ℝ) (hw : 0 < w) :
    μ {x | BadCombination A T d shift w w x} ≤
      powerLaw (spacingBase L C M ρ β s ^ n) (spacingExponent β s) (w / σ) :=
  (badCombination_measure A hbound _ _ _ _ _).trans
    (occupation_spacing A hμ hρ hs hsβ hβ hM hC hm hσ hd hn shift hw)

/-- All bounded-height signed integer combinations, simultaneously. -/
theorem jacobi_signed
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hbound : ∀ᵐ x ∂μ, Bounded (A.sample x) M)
    (K : ℕ) (shift : (Fin n → ℤ) → ℝ) (hw : 0 < w) :
    μ {x | BadCombination A (integerTests K n) (fun t a => (t a : ℝ)) shift w w x} ≤
      powerLaw (spacingBase (Nat.log 2 (2*K) + 2) (2 * (K : ℝ) + 1) M ρ β s ^ n)
        (spacingExponent β s) w :=
  (badCombination_measure A hbound _ _ _ _ _).trans
    (integer_spacing A hμ hρ hs hsβ hβ hM K shift hw)

/-- Arbitrary finite real alphabets are allowed as well. -/
theorem jacobi_alphabet
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hbound : ∀ᵐ x ∂μ, Bounded (A.sample x) M)
    (S : Finset ℝ) (hσ : 0 < σ) (shift : (Fin n → ℝ) → ℝ) (hw : 0 < w) :
    μ {x | BadCombination A
      ((Fintype.piFinset fun _ : Fin n => S).filter fun t => ∃ a, σ ≤ |t a|) id shift w w x} ≤
      powerLaw (spacingBase S.card S.card M ρ β s ^ n) (spacingExponent β s) (w / σ) := by
  apply jacobi_spacing A hμ hρ hs hsβ hβ hM hbound (Nat.cast_nonneg _) _ hσ _ _ shift hw
  · have hh := card_filter_le (Fintype.piFinset fun _ : Fin n => S)
      (fun t => ∃ a, σ ≤ |t a|)
    rw [Fintype.card_piFinset_const] at hh
    exact_mod_cast hh
  · intro t ht
    exact OccupationSum.of_alphabet S (Fintype.mem_piFinset.mp (mem_filter.mp ht).1)
  · exact fun t ht => (mem_filter.mp ht).2


/-- The sharper exponent for the event that all field derivatives of
some member of the list are small. -/
theorem jacobi_flatness
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hbound : ∀ᵐ x ∂μ, Bounded (A.sample x) M)
    (hC : 0 ≤ C) (hm : (T.card : ℝ) ≤ C ^ n)
    (hσ : 0 < σ) (hd : ∀ t ∈ T, OccupationSum (d t) L)
    (hn : ∀ t ∈ T, ∃ a, σ ≤ |d t a|) (hw : 0 < w) :
    μ {x | ∃ t ∈ T, ∀ i, |fieldDerivative (A.sumLevels (d t)) i x| ≤ w} ≤
      powerLaw (spacingBase L C M ρ β s ^ n) (slopeExponent β s) (w / σ) := by
  refine (measure_mono_ae ?_).trans
    (occupation_flatness A hμ hρ hs hsβ hβ hM hC hm hσ hd hn hw)
  filter_upwards [hbound, ae_simple A.hopping_hermitian hμ hρ (hs.trans hsβ) hβ] with x hx he
  rintro ⟨t, ht, hf⟩
  refine ⟨hx, t, ht, fun i => ?_⟩
  have hi := hf i
  rw [fieldDerivative, (A.hasDerivAt_sumLevels (d t) x i he).deriv] at hi
  exact hi

end Mbl.Jacobi
