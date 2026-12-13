module

public import Mbl.Jacobi.Spacing
public import Mbl.Jacobi.Operator
public import Mbl.Localization.Diagonalizer

/-!
# All many-body gaps in the random-field exchange chain

The physical exchange matrix acts on all bit configurations, with an
arbitrary fixed hopping amplitude on each bond. Its occupation
eigenbasis is complete. Every difference of two occupation energies uses
at most two weighted subsets of the one-particle spectrum, and there are
at most 3^n distinct coefficient vectors. Thus a single bound controls
all pairs and every magnetization sector together.
-/

@[expose] public section
noncomputable section

open Finset Function Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi

open Probability Memory.Ising Mbl.Localization

variable {n : ℕ} {x : Fin n → ℝ} {M ρ β s w r z : ℝ}

/-- The natural embedding of a finite path in the integer line. -/
def position (i : Fin n) : ℤ := i.val

theorem position_injective : Injective (position (n := n)) := by
  intro i j h
  unfold position at h
  exact Fin.ext (by exact_mod_cast h : i.val = j.val)

namespace Chain

variable (A : Chain n)

theorem hopping_path : PathMatrix position A.hopping := by
  intro i j hij
  by_contra h
  unfold distance position at h
  have hij' : i ≠ j := by intro hh; subst j; simp at h
  have h1 : site i ≠ j.val := by unfold site; omega
  have h2 : site j ≠ i.val := by unfold site; omega
  apply hij
  simp [hopping, matrix, edgeMatrix, hij', h1, h2]

/-- Onsite occupation energies and nearest-neighbor exchange, acting on
the full 2^n dimensional spin space. -/
def spin (x : Fin n → ℝ) := Spin.exchange (A.hopping + diagonal x)

/-- The labelled many-body energies of this operator. -/
def spinLevels (x : Fin n → ℝ) := Spin.energy (levels A.hopping_hermitian x)

theorem spin_diagonalization (x : Fin n → ℝ) : HasLevels (A.spin x) (A.spinLevels x) :=
  Spin.exists_ordered_diagonalizer position_injective (Spin.path_diagonal A.hopping_path x)
    (modeBasis A.hopping_hermitian x)

theorem spin_hermitian (x : Fin n → ℝ) : (A.spin x).IsHermitian :=
  (A.spin_diagonalization x).hermitian

lemma spin_sum (p : Bits (Fin n)) (x : Fin n → ℝ) :
    A.spinLevels x p = A.sumLevels (fun i => if p i then 1 else 0) x := by
  simp [spinLevels, Spin.energy, sumLevels, energySum, ite_mul]

theorem spin_regular (hs : Injective (levels A.hopping_hermitian x)) :
    RegularLevels A.spinLevels x := by
  intro a i
  simp only [A.spin_sum]
  exact (A.hasDerivAt_sumLevels _ _ _ hs).differentiableAt

end Chain

/-- Difference of two binary occupation patterns. -/
def signedBits (p q : Bits (Fin n)) (i : Fin n) : ℤ :=
  (if p i then 1 else 0) - (if q i then 1 else 0)

lemma signedBits_mem {p q : Bits (Fin n)} (hpq : p ≠ q) :
    signedBits p q ∈ integerTests 1 n := by
  rw [mem_integerTests]
  constructor
  · intro h
    apply hpq
    ext i
    have hi := congrFun h i
    cases hp : p i <;> cases hq : q i <;> simp_all [signedBits]
  · intro i
    cases hp : p i <;> cases hq : q i <;> norm_num [signedBits, hp, hq]

lemma signedBits_energy (A : Chain n) (p q : Bits (Fin n)) (x : Fin n → ℝ) :
    A.spinLevels x p - A.spinLevels x q =
      A.sumLevels (fun i => (signedBits p q i : ℝ)) x := by
  unfold Chain.spinLevels Spin.energy Chain.sumLevels energySum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases hp : p i <;> cases hq : q i <;> simp [signedBits, hp, hq]

/-- Every ternary coefficient vector has a two-subset representation. -/
lemma ternary_occupation {t : Fin n → ℤ} (ht : t ∈ integerTests 1 n) :
    OccupationSum (fun i => (t i : ℝ)) 2 := by
  let P := univ.filter fun i => t i = 1
  let N := univ.filter fun i => t i = -1
  have h := ((OccupationSum.zero (J := Fin n)).add_indicator N (-1)).add_indicator P 1
  convert h using 1
  ext i
  have hh := abs_le.mp ((mem_integerTests.mp ht).2 i)
  have hc : t i = 1 ∨ t i = -1 ∨ t i = 0 := by omega
  rcases hc with he | he | he <;> norm_num [P, N, he]

lemma ternary_normalized {t : Fin n → ℤ} (ht : t ∈ integerTests 1 n) :
    ∃ i, (1 : ℝ) ≤ |(t i : ℝ)| := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (mem_integerTests.mp ht).1
  exact ⟨a, by exact_mod_cast Int.one_le_abs ha⟩

theorem spin_pair_subset (A : Chain n) (h : PairTest A.spinLevels w r x) :
    BadCombination A (integerTests 1 n) (fun t i => (t i : ℝ)) (fun _ => 0) w r x := by
  by_cases hs : Injective (levels A.hopping_hermitian x)
  · obtain ⟨p,q,hpq,hh⟩ := h.resolve_left (not_not.mpr (A.spin_regular hs))
    refine Or.inr ⟨signedBits p q, signedBits_mem hpq, ?_⟩
    simpa only [signedBits_energy, sub_zero] using hh
  · exact Or.inl hs

/-- Exponential base for the two tests on the entire spin space. -/
def spinBase (M ρ β s : ℝ) := spacingBase 2 3 M ρ β s

variable {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]

private lemma ternary_card (n : ℕ) : ((integerTests 1 n).card : ℝ) ≤ (3 : ℝ) ^ n := by
  have h := integerTests_card 1 n
  norm_num at h
  exact h

theorem spin_pair_measure (A : Chain n)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hbound : ∀ᵐ x ∂μ, Bounded (A.sample x) M) (hw : 0 < w) :
    μ {x | PairTest A.spinLevels w w x} ≤
      powerLaw (spinBase M ρ β s ^ n) (spacingExponent β s) w := by
  have hh := jacobi_spacing A hμ hρ hs hsβ hβ hM hbound (by norm_num)
    (ternary_card n) zero_lt_one (fun _ ht => ternary_occupation ht)
      (fun _ ht => ternary_normalized ht) (fun _ => 0) hw
  rw [div_one] at hh
  exact (measure_mono fun _ h => spin_pair_subset A h).trans hh

/-- The partial probability on the event of bounded entries. -/
theorem spin_pair_scaled_on (A : Chain n)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hz : 0 < z) :
    μ {x | Bounded (A.sample x) M ∧
      PairTest A.spinLevels (z ^ (1 + β + 2*s)) (z ^ (1 + β + s)) x} ≤
      powerLaw (spinBase M ρ β s ^ n) (s * β) z := by
  have hh := failure_scaled A hμ hρ hs.le hsβ hβ hM (by norm_num)
    (ternary_card n) zero_lt_one (fun _ ht => ternary_occupation ht)
      (fun _ ht => ternary_normalized ht) (fun _ => 0) hz
  rw [one_mul, one_mul] at hh
  refine (measure_mono ?_).trans hh
  rintro x ⟨hx,h⟩
  exact badCombination_subset A hx (spin_pair_subset A h)

theorem spin_pair_scaled (A : Chain n)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hbound : ∀ᵐ x ∂μ, Bounded (A.sample x) M) (hz : 0 < z) :
    μ {x | PairTest A.spinLevels (z ^ (1 + β + 2*s)) (z ^ (1 + β + s)) x} ≤
      powerLaw (spinBase M ρ β s ^ n) (s * β) z := by
  refine (measure_mono_ae ?_).trans (spin_pair_scaled_on A hμ hρ hs hsβ hβ hM hz)
  exact hbound.mono fun _ hx h => ⟨hx,h⟩

/-- The physical spin spectrum, including its ordinary first derivatives,
satisfies the two tests simultaneously. -/
theorem spin_physical_scaled (A : Chain n)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hbound : ∀ᵐ x ∂μ, Bounded (A.sample x) M) (hz : 0 < z) :
    μ {x | PhysicalTest A.spin_hermitian (z ^ (1 + β + 2*s)) (z ^ (1 + β + s)) x} ≤
      powerLaw (spinBase M ρ β s ^ n) (s * β) z := by
  refine (measure_mono ?_).trans (spin_pair_scaled A hμ hρ hs hsβ hβ hM hbound hz)
  exact fun _ h => physicalTest_of_pair A.spin_diagonalization (by positivity) h

/-- All physical gaps and all their first derivatives at a common
threshold. The constants are independent of all hopping amplitudes
within the entry bound, and in particular include fixed hopping. -/
theorem spin_physical_spacing (A : Chain n)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hbound : ∀ᵐ x ∂μ, Bounded (A.sample x) M) (hw : 0 < w) :
    μ {x | PhysicalTest A.spin_hermitian w w x} ≤
      powerLaw (spinBase M ρ β s ^ n) (spacingExponent β s) w := by
  refine (measure_mono ?_).trans (spin_pair_measure A hμ hρ hs hsβ hβ hM hbound hw)
  exact fun _ h => physicalTest_of_pair A.spin_diagonalization hw.le h

end Mbl.Jacobi
