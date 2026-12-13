module

public import Mbl.Jacobi.Product
public import Mbl.Jacobi.Nested

/-!
# Simultaneous probability estimate for the first two responses

Only the diagonal of the tridiagonal matrix is randomized. One event
ensures simplicity and a quantitative lower bound on at least one entry
of the first or second response for every real vector of spectral weights.
No union bound over the weights is needed.
-/

@[expose] public section
noncomputable section

open Finset Function Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi

open Probability

variable {n : ℕ}

namespace Chain

/-- Keep all hopping amplitudes of A, and set its diagonal to the new
disorder configuration. -/
def sample (A : Chain n) (x : Fin n → ℝ) : Chain n := {A with v := extend x}

/-- The off-diagonal part of a chain. -/
def hopping (A : Chain n) := (A.sample 0).matrix

theorem hopping_hermitian (A : Chain n) : A.hopping.IsHermitian := (A.sample 0).hermitian

theorem matrix_sample (A : Chain n) (x : Fin n → ℝ) :
    (A.sample x).matrix = A.hopping + diagonal x := by
  unfold hopping matrix
  have ed (y : Fin n → ℝ) : (fun i => (A.sample y).v (site i)) = y := by
    ext i
    exact extend_site y i
  have he : (A.sample x).edgeMatrix = (A.sample 0).edgeMatrix := rfl
  rw [ed, ed, he, show diagonal (0 : Fin n → ℝ) = (0 : Matrix (Fin n) (Fin n) ℝ) from
    diagonal_zero]
  abel

theorem sample_levels (A : Chain n) (x : Fin n → ℝ) :
    (A.sample x).modes.e = levels A.hopping_hermitian x := by
  have he {B C : Matrix (Fin n) (Fin n) ℝ} (hb : B.IsHermitian) (hc : C.IsHermitian)
      (h : B = C) : hb.eigenvalues = hc.eigenvalues := by subst C; rfl
  exact he (A.sample x).hermitian (A.hopping_hermitian.add (isHermitian_diagonal x))
    (A.matrix_sample x)

end Chain

variable (A : Chain n) {M ω τ B : ℝ}

/-- The simultaneous failure event, restricted to bounded entries as
in the deterministic estimate. -/
def BadJet (M B : ℝ) (x : Fin n → ℝ) : Prop :=
  Bounded (A.sample x) M ∧
    (¬ Injective (A.sample x).modes.e ∨
      ∃ d : Fin n → ℝ, (∃ a, 1 ≤ |d a|) ∧ (A.sample x).modes.SmallJet d B)

/-- The two tests on the disorder imply all the response bounds. -/
lemma badJet_subset (hω : 0 < ω) (hω' : ω ≤ 1) (hτ : 0 < τ)
    (hB : 0 ≤ B) (hcost : Modes.jetCost M ^ n * B ≤ ω * τ) :
    {x | BadJet A M B x} ⊆
      {x | ¬ GoodPaths x ω} ∪ {x | SmallProduct A.hopping_hermitian (3 * M) τ x} := by
  rintro x ⟨hx, hbad⟩
  by_contra h
  have hp : GoodPaths x ω := not_not.mp fun h' => h (Or.inl h')
  let S := (A.sample x).modes
  have hsep (a : Fin n) : τ < |S.separation a| := by
    apply lt_of_not_ge
    intro he
    apply h
    right
    refine ⟨a, ?_, ?_⟩
    · rw [← A.sample_levels]
      exact abs_le.mp (S.energy_bound hx a)
    · rw [← A.sample_levels]
      exact he
  have hi : Injective S.e := by
    intro a b hab
    by_contra hne
    have hz : S.separation a = 0 := prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne, mem_univ b⟩)
      (sub_eq_zero.mpr hab)
    have hh := hsep a
    rw [hz, abs_zero] at hh
    exact hτ.not_ge hh.le
  obtain ⟨d, ⟨a, ha⟩, hd⟩ := hbad.resolve_left (not_not.mpr hi)
  have hh := S.jet_bound d hx hi hω hω' hp hB hd a
  rw [abs_mul] at hh
  have he := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (abs_nonneg (S.separation a)) ha) hω.le
  exact (mul_lt_mul_of_pos_left (hsep a) hω).not_ge (he.trans (hh.trans hcost))

variable {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] {ρ β s : ℝ}

/-- A single probability bound for every real linear combination with
at least one coefficient of magnitude at least one. -/
theorem badJet_measure (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hω : 0 < ω) (hω' : ω ≤ 1) (hτ : 0 < τ)
    (hB : 0 ≤ B) (hcost : Modes.jetCost M ^ n * B ≤ ω * τ) :
    μ {x | BadJet A M B x} ≤
      powerLaw ((4 * tailCost ρ β s) ^ n) s ω +
      powerLaw (productBase (3 * M) ρ β s ^ n) (s * β) τ := by
  refine (measure_mono (badJet_subset A hω hω' hτ hB hcost)).trans
    ((measure_union_le _ _).trans (add_le_add (goodPaths_measure hμ hρ hs hsβ hω) ?_))
  simpa only [Fintype.card_fin] using smallProduct_exponential A.hopping_hermitian
    hμ hρ hs hsβ hβ (by linarith : 0 ≤ 3 * M) hτ

end Mbl.Jacobi
