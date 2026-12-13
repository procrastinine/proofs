module

public import Mbl.Jacobi.FrameMeasure
public import Mbl.Jacobi.Variations

/-!
# Two tests for a sum of levels of a random Jacobi matrix

A single event controls the response of every linear combination, with
no restriction on its coefficients. Outside that event an unusually flat
sum has a large mixed second response, and a sum that is small without
being flat has a large first response. This separates all probability
costs before the scales are chosen.
-/

@[expose] public section
noncomputable section

open Finset Function Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi

open Probability

variable {n : ℕ} {A : Chain n} {x d : Fin n → ℝ} {c M w r B σ : ℝ}

namespace Modes

variable (S : Modes A)

/-- A linear combination of one-particle energies. -/
def energy (d : Fin n → ℝ) := ∑ a, d a * S.e a

lemma rescale (hσ : 0 < σ)
    (h₁ : ∀ i : Fin n, |S.gradient d (site i)| ≤ σ * B)
    (h₂ : ∀ i j : Fin n, |S.hessian d (site i) (site j)| ≤ σ * B) :
    S.SmallJet (fun a => d a / σ) B := by
  have ht (f : Fin n → ℝ) (hf : |∑ a, d a * f a| ≤ σ * B) :
      |∑ a, d a / σ * f a| ≤ B := by
    simp only [div_mul_eq_mul_div, ← sum_div, abs_div, abs_of_pos hσ]
    exact (div_le_iff₀ hσ).mpr (by rwa [mul_comm])
  constructor
  · intro i hi hn
    obtain ⟨a,rfl⟩ := exists_site hi hn
    exact ht _ (h₁ a)
  · intro i j hi hn hj hm
    obtain ⟨a,rfl⟩ := exists_site hi hn
    obtain ⟨b,rfl⟩ := exists_site hj hm
    exact ht _ (h₂ a b)

/-- The two thresholds can differ. In particular the slope test can
use a larger threshold than the value test. -/
def Failure (d : Fin n → ℝ) (c w r : ℝ) : Prop :=
  |S.energy d - c| ≤ w ∨ ∀ i : Fin n, |S.gradient d (site i)| ≤ r

end Modes

/-- A value or slope test for any member of a finite list, or a
multiple one-particle eigenvalue. The bound M applies to the actual
entries of the sampled matrix. -/
def Failure {J : Type*} (A : Chain n) (M : ℝ) (T : Finset J)
    (d : J → Fin n → ℝ) (c : J → ℝ) (w r : ℝ) (x : Fin n → ℝ) : Prop :=
  Bounded (A.sample x) M ∧
    (¬Injective (A.sample x).modes.e ∨
      ∃ t ∈ T, (A.sample x).modes.Failure (d t) (c t) w r)

/-- These events are unions of closed-witness projections over sites
or ordered pairs of sites. -/
def valueEvent (A : Chain n) (d : Fin n → ℝ) (c w r : ℝ) : Set (Fin n → ℝ) :=
  ⋃ i, {x | Frame.Event A.hopping (Frame.localField i)
    (Frame.energy d) (Frame.mass d i) c w r x}

def slopeEvent (A : Chain n) (d : Fin n → ℝ) (r B : ℝ) : Set (Fin n → ℝ) :=
  ⋃ i, ⋃ j, {x | Frame.Event A.hopping (Frame.localField i)
    (Frame.rate d) (Frame.mixed d j) 0 r B x}

lemma failure_cases (hσ : 0 < σ) (hr : r ≤ σ * B)
    (hd : ∃ a, σ ≤ |d a|) (hx : Bounded (A.sample x) M) (hgood : ¬BadJet A M B x)
    (hf : (A.sample x).modes.Failure d c w r) :
    x ∈ valueEvent A d c w r ∪ slopeEvent A d r (σ * B) := by
  let S := (A.sample x).modes
  have hs : Injective S.e := by_contra fun h => hgood ⟨hx, Or.inl h⟩
  have he (i : Fin n) := S.frame A.hopping_hermitian (A.matrix_sample x) hs i
  by_cases hg : ∀ i : Fin n, |S.gradient d (site i)| ≤ r
  · have hlarge : ∃ i j : Fin n, σ * B < |S.hessian d (site i) (site j)| := by
      by_contra! h
      obtain ⟨a, ha⟩ := hd
      apply hgood
      refine ⟨hx, Or.inr ⟨_, ⟨a, ?_⟩, S.rescale hσ (fun i => (hg i).trans hr) h⟩⟩
      rw [abs_div, abs_of_pos hσ, one_le_div hσ]
      exact ha
    obtain ⟨i, j, hij⟩ := hlarge
    right
    apply Set.mem_iUnion.mpr
    refine ⟨i, Set.mem_iUnion.mpr ⟨j, ⟨S.data i, he i, ?_, ?_⟩⟩⟩
    · rw [sub_zero, S.rate_eq]
      exact hg i
    · rw [S.mixed_eq]
      exact hij.le
  · have hv : |S.energy d - c| ≤ w := hf.resolve_right hg
    push Not at hg
    obtain ⟨i, hi⟩ := hg
    left
    exact Set.mem_iUnion.mpr ⟨i, ⟨S.data i, he i, hv, hi.le⟩⟩

variable {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] {L : ℕ}
    {q : ℝ → ℝ≥0∞} {ρ β s ω τ : ℝ}

/-- Explicit price for all coordinate tests of one linear combination. -/
def testCost (n L : ℕ) (q : ℝ → ℝ≥0∞) (w r b : ℝ) : ℝ≥0∞ :=
  let D := (OccupationSum.rankBound n L : ℝ≥0∞)
  n * (2 * D * q (8 * w / r)) + n * (n * (4 * D ^ 2 * q (8 * r / b)))

theorem tests_measure (A : Chain n) (hμ : ∀ i, ConditionalBound μ i q)
    (hd : OccupationSum d L) (c : ℝ) (hw : 0 < w) (hr : 0 < r) (hB : 0 < B) :
    μ (valueEvent A d c w r ∪ slopeEvent A d r B) ≤ testCost n L q w r B := by
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum (s := univ)
      (fun i _ => Frame.energy_measure A.hopping_hermitian
        (Frame.localField_hermitian i) (hμ i) hd c hw hr)).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have hsum (i : Fin n) : μ (⋃ j, {x | Frame.Event A.hopping (Frame.localField i)
          (Frame.rate d) (Frame.mixed d j) 0 r B x}) ≤
        n * (4 * (OccupationSum.rankBound n L : ℝ≥0∞) ^ 2 * q (8 * r / B)) := by
      refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum (s := univ)
        (fun j _ => Frame.rate_measure A.hopping_hermitian
          (Frame.localField_hermitian i) (hμ j) hd 0 hr hB)).trans_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (measure_iUnion_fintype_le _ _).trans
      ((sum_le_sum (s := univ) (fun i _ => hsum i)).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {J : Type*} {T : Finset J} {weights : J → Fin n → ℝ}

/-- A bound before any optimization, with independent cutoffs on the
nested field differences and on the spectral separation products. -/
theorem failure_measure (A : Chain n)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hω : 0 < ω) (hω' : ω ≤ 1) (hτ : 0 < τ)
    (hB : 0 < B) (hcost : Modes.jetCost M ^ n * B ≤ ω * τ)
    (hσ : 0 < σ) (hd : ∀ t ∈ T, OccupationSum (weights t) L)
    (hn : ∀ t ∈ T, ∃ a, σ ≤ |weights t a|) (shift : J → ℝ)
    (hw : 0 < w) (hr : 0 < r) (hr' : r ≤ σ * B) :
    μ {x | Failure A M T weights shift w r x} ≤
      powerLaw ((4 * tailCost ρ β s) ^ n) s ω +
      powerLaw (productBase (3 * M) ρ β s ^ n) (s * β) τ +
      T.card * testCost n L (powerLaw ρ β) w r (σ * B) := by
  let E t := valueEvent A (weights t) (shift t) w r ∪ slopeEvent A (weights t) r (σ * B)
  have hsub : {x | Failure A M T weights shift w r x} ⊆
      {x | BadJet A M B x} ∪ ⋃ t ∈ T, E t := by
    rintro x ⟨hx, h⟩
    by_cases hg : BadJet A M B x
    · exact Or.inl hg
    obtain ⟨t, ht, hf⟩ := h.resolve_left fun h => hg ⟨hx, Or.inl h⟩
    exact Or.inr (Set.mem_biUnion ht (failure_cases hσ hr' (hn t ht) hx hg hf))
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (badJet_measure A hμ hρ hs hsβ hβ hM hω hω' hτ hB.le hcost) ?_))
  refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum (s := T)
    (fun t ht => tests_measure A hμ (hd t ht) (shift t) hw hr (mul_pos hσ hB))).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul]

end Mbl.Jacobi
