module

public import Mbl.Jacobi.AlmostSure
public import Mbl.Probability.Crossing
public import Mathlib.Data.Matrix.Block

/-!
# Spacing in a direct sum of Hamiltonians

The size of a sector can depend on the conserved labels. A failure of
the joint gap and derivative tests either occurs inside one sector or is
a close pair across two sectors. For the latter, separation by field
expectations suffices. All sectors may use the same correlated disorder.
-/

@[expose] public section
noncomputable section

open Function Matrix Finset MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi.Sectors

open Probability Memory

variable {I Ω : Type*} [DecidableEq I] {J : Ω → Type*}
    [∀ τ, Fintype (J τ)] [∀ τ, DecidableEq (J τ)]
    (S : ∀ τ, SpectralBlock I (J τ)) {w r κ : ℝ}

/-- Label each level by its sector and a label internal to that sector. -/
def labels (x : I → ℝ) (a : Σ τ, J τ) : ℝ := (S a.1).levels x a.2

/-- Distinct sectors are separated by field expectations. -/
def Separated (κ : ℝ) : Prop := ∀ τ σ, τ ≠ σ → (S τ).Separated (S σ) κ

variable [Fintype Ω] [DecidableEq Ω]

/-- The physical operator on all sectors. -/
def operator (x : I → ℝ) := blockDiagonal' fun τ => (S τ).H x

theorem spectrum (x : I → ℝ) : HasLevels (operator S x) (labels S x) := by
  choose U hU he using fun τ => (S τ).spectrum x
  refine ⟨blockDiagonal' U, ?_, ?_⟩
  · rw [Unitary.mem_iff, star_eq_conjTranspose, blockDiagonal'_conjTranspose,
      ← blockDiagonal'_mul, ← blockDiagonal'_mul]
    have hl (τ : Ω) : (U τ)ᴴ * U τ = 1 := (Unitary.mem_iff.mp (hU τ)).1
    have hr (τ : Ω) : U τ * (U τ)ᴴ = 1 := (Unitary.mem_iff.mp (hU τ)).2
    simp_rw [hl, hr]
    exact ⟨blockDiagonal'_one, blockDiagonal'_one⟩
  · have hc : coords (blockDiagonal' U) (operator S x) =
        blockDiagonal' (fun τ => coords (U τ) ((S τ).H x)) := by
      rw [coords, operator, star_eq_conjTranspose, blockDiagonal'_conjTranspose,
        ← blockDiagonal'_mul, ← blockDiagonal'_mul]
      rfl
    rw [hc]
    simp_rw [he]
    exact blockDiagonal'_diagonal (fun τ a => ((S τ).levels x a : ℂ))

theorem hermitian (x : I → ℝ) : (operator S x).IsHermitian := (spectrum S x).hermitian

omit [Fintype Ω] [DecidableEq Ω] in
lemma separated_derivative (hsep : Separated S κ) {x : I → ℝ} {τ σ : Ω} (ht : τ ≠ σ)
    (hs : Injective ((S τ).levels x)) (hs' : Injective ((S σ).levels x))
    (a : J τ) (b : J σ) :
    ∃ i, κ ≤ |fieldDerivative (fun y => (S τ).levels y a - (S σ).levels y b) i x| := by
  obtain ⟨p,hp⟩ := ((S τ).spectrum x).state a
  obtain ⟨q,hq⟩ := ((S σ).spectrum x).state b
  obtain ⟨i,hi⟩ := hsep τ σ ht x p q
  refine ⟨i, ?_⟩
  have hd := ((S τ).derivative hs i p hp).fun_sub ((S σ).derivative hs' i q hq)
  rwa [fieldDerivative, hd.deriv]

omit [Fintype Ω] [DecidableEq Ω] in
/-- At a sample passing all the tests inside sectors, a failure for
the full list must be an actual small gap across sectors. -/
theorem pair_subset (hsep : Separated S κ) (hw : 0 ≤ w) (hr : r < κ)
    {x : I → ℝ} (h : PairTest (labels S) w r x) :
    (∃ τ, PairTest (S τ).levels w r x) ∨
    ∃ τ σ, τ ≠ σ ∧ ∃ a b, |(S τ).levels x a - (S σ).levels x b| ≤ w := by
  by_cases hbad : ∃ τ, PairTest (S τ).levels w r x
  · exact Or.inl hbad
  have hg : ∀ τ, ¬PairTest (S τ).levels w r x := not_exists.mp hbad
  have hc : RegularLevels (labels S) x := fun a i => regularLevels_of_good (hg a.1) a.2 i
  obtain ⟨⟨τ,a⟩,⟨σ,b⟩,hne,hh⟩ := h.resolve_left (not_not.mpr hc)
  by_cases ht : τ = σ
  · subst σ
    exact False.elim (hg τ (Or.inr ⟨a,b,fun hab => hne (by rw [hab]),hh⟩))
  refine Or.inr ⟨τ,σ,ht,a,b,hh.resolve_right ?_⟩
  intro hflat
  obtain ⟨i,hi⟩ := separated_derivative S hsep ht
    (injective_of_good (hg τ) hw) (injective_of_good (hg σ) hw) a b
  exact (not_le.mpr hr) (hi.trans (hflat i))

variable [Fintype I] {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {q : ℝ → ℝ≥0∞}

omit [DecidableEq Ω] in
theorem crossing_measure (hμ : ∀ i, ConditionalBound μ i q) (hw : 0 < w)
    (hκ : 0 < κ) (hsep : Separated S κ) :
    μ {x | ∃ τ σ, τ ≠ σ ∧ ∃ a b, |(S τ).levels x a - (S σ).levels x b| ≤ w} ≤
      (Fintype.card I : ℝ≥0∞) *
        (2 * (Fintype.card (Σ τ, J τ) : ℝ≥0∞) ^ 2 * q (8 * w / κ)) := by
  let W := fun τ σ => {x | τ ≠ σ ∧ ∃ a b, |(S τ).levels x a - (S σ).levels x b| ≤ w}
  let d := fun τ => (Fintype.card (J τ) : ℝ≥0∞)
  let C : ℝ≥0∞ := Fintype.card I * 2 * q (8 * w / κ)
  have h (τ σ : Ω) : μ (W τ σ) ≤ C * (d τ * d σ) := by
    by_cases ht : τ = σ
    · simp [W,ht]
    refine (measure_mono (s := W τ σ) fun _ he => he.2).trans
      (((S τ).crossing_measure (S σ) hμ hw hκ (hsep _ _ ht)).trans ?_)
    unfold C d
    exact le_of_eq (by ring)
  simp only [Set.ofPred_exists]
  refine (measure_iUnion_fintype_le μ _).trans ?_
  calc
    _ ≤ ∑ τ, ∑ σ, C * (d τ * d σ) := sum_le_sum fun τ _ =>
      (measure_iUnion_fintype_le μ _).trans (sum_le_sum fun σ _ => h τ σ)
    _ = C * ((∑ τ, d τ) ^ 2) := by rw [sq, sum_mul_sum]; simp only [mul_sum]
    _ = _ := by
      simp only [Fintype.card_sigma, Nat.cast_sum, C, d]
      ring

/-- The geometric and probabilistic inputs are separate. Each sector can
use any available estimate for its own spectral tests. -/
theorem physical_measure_on (P : Ω → (I → ℝ) → Prop)
    (hμ : ∀ i, ConditionalBound μ i q) (hw : 0 < w)
    (hκ : 0 < κ) (hsep : Separated S κ) (hr : r < κ) :
    μ {x | (∀ τ, P τ x) ∧ PhysicalTest (hermitian S) w r x} ≤
      (∑ τ, μ {x | P τ x ∧ PairTest (S τ).levels w r x}) +
      (Fintype.card I : ℝ≥0∞) *
        (2 * (Fintype.card (Σ τ, J τ) : ℝ≥0∞) ^ 2 * q (8 * w / κ)) := by
  have h := crossing_measure S hμ hw hκ hsep
  have hu : μ {x | ∃ τ, P τ x ∧ PairTest (S τ).levels w r x} ≤
      ∑ τ, μ {x | P τ x ∧ PairTest (S τ).levels w r x} := by
    rw [Set.ofPred_exists]
    exact measure_iUnion_fintype_le _ _
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add hu h))
  rintro x ⟨hp,hx⟩
  refine (pair_subset S hsep hw.le hr (physicalTest_of_pair (spectrum S) hw.le hx)).imp_left ?_
  rintro ⟨τ,ht⟩
  exact ⟨τ,hp τ,ht⟩

theorem physical_measure (hμ : ∀ i, ConditionalBound μ i q) (hw : 0 < w)
    (hκ : 0 < κ) (hsep : Separated S κ) (hr : r < κ) :
    μ {x | PhysicalTest (hermitian S) w r x} ≤
      (∑ τ, μ {x | PairTest (S τ).levels w r x}) +
      (Fintype.card I : ℝ≥0∞) *
        (2 * (Fintype.card (Σ τ, J τ) : ℝ≥0∞) ^ 2 * q (8 * w / κ)) := by
  simpa using physical_measure_on S (fun _ _ => True) hμ hw hκ hsep hr

end Mbl.Jacobi.Sectors
