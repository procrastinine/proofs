module

public import Mbl.Localization.Patterns

/-!
# Localization simultaneously for all background sectors

A common realization of the fields may underlie many different hopping
matrices. If each pair of intervals sees only exponentially many
different restrictions in its radius, a single exceptional set controls
every member of the family at once. No union over all sectors is needed.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset MeasureTheory Mbl.Probability
open scoped ENNReal

variable {I Ω : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ}
    {i j : I} {A : Ω → Matrix I I ℝ} {K : ℕ} {M t ρ β s : ℝ}
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- Cost of an exceptional event with a choice among at most K^m tests. -/
theorem finite_cost {α : Type*} {F : Finset α} {m : ℕ} {b : ℝ}
    (hc : F.card ≤ K ^ m) :
    (∑ _ ∈ F, ENNReal.ofReal (b ^ m)) ≤ ENNReal.ofReal (((K : ℝ) * b) ^ m) := by
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_left (show (F.card : ℝ≥0∞) ≤ ↑(K ^ m : ℕ) from Nat.cast_le.mpr hc)
    (ENNReal.ofReal (b ^ m))).trans_eq ?_
  rw [mul_pow, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
    Nat.cast_pow]

/-- At a given pair, the only sector data entering the exceptional
event are the two compressed matrices. -/
theorem PatternBound.pair_failure (hpat : PatternBound p A K)
    (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : ∀ τ, PathMatrix p (A τ)) (hij : i ≠ j)
    (ht : 0 < t) (ht' : t ≤ 1) (h : ∀ τ, Hopping (A τ) (t ^ 2)) (M : ℝ) :
    μ {x | ∃ τ, DiagonalBound (A τ) x M ∧ ∃ U : Modes (A τ + diagonal x),
      4 * decayRate M t ^ (radius p i j + 1) < U.overlap i j} ≤
      ENNReal.ofReal ((K * failureRate ρ β s t) ^ (radius p i j + 1)) := by
  obtain ⟨F, hc, hf⟩ := hpat i j hij
  let r := radius p i j
  let S := window (distance p i) r
  let T := window (distance p j) r
  let E := fun B : Matrix I I ℝ => {x | ∃ z, |principal B S x z| < t ^ (r + 1) ∧
    |principal B T x z| < t ^ (r + 1)}
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le F E).trans ?_)
  · rintro x ⟨τ, hm, U, he⟩
    obtain ⟨B, hB, hS, hT⟩ := hf τ
    refine Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨hB, ?_⟩⟩
    by_contra hn
    apply he.not_ge
    refine pair_overlap hp (ha τ) ht ht' (h τ) hm ?_ U
    rintro ⟨z, hz, hz'⟩
    exact hn ⟨z, (hS.principal_eq x z) ▸ hz, (hT.principal_eq x z) ▸ hz'⟩
  · refine (Finset.sum_le_sum fun B _ => ?_).trans
      (finite_cost (b := failureRate ρ β s t) hc)
    exact (pair_resonance hμ hρ hs hsβ (pow_pos ht (r + 1))
      (pair_disjoint hp hij) B B).trans
      (pair_price hρ hsβ ht (window_card hp i r) (window_card hp j r))

/-- Uniform simultaneous localization, including an infinite family when
its local restrictions obey the counting bound. -/
theorem PatternBound.anderson (hpat : PatternBound p A K)
    (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : ∀ τ, PathMatrix p (A τ))
    (ht : 0 < t) (ht' : t ≤ 1) (h : ∀ τ, Hopping (A τ) (t ^ 2))
    (hb : K * failureRate ρ β s t < 1)
    (hm : ∀ᵐ x ∂μ, ∀ τ, DiagonalBound (A τ) x M) (i : I) :
    let b := K * failureRate ρ β s t
    μ {x | ∃ τ, ∃ U : Modes (A τ + diagonal x), ¬ LocalizedAt p i U (decayRate M t)} ≤
      ENNReal.ofReal (4 * b / (1 - b)) := by
  let b := K * failureRate ρ β s t
  let E := fun j => {x | ∃ τ, DiagonalBound (A τ) x M ∧ ∃ U : Modes (A τ + diagonal x),
    4 * decayRate M t ^ (radius p i j + 1) < U.overlap i j}
  have h0 : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (failureRate_nonneg _ _ _ ht.le)
  refine (measure_mono_ae ?_).trans ((measure_biUnion_finset_le (Finset.univ.erase i) E).trans ?_)
  · refine hm.mono ?_
    rintro x hx ⟨τ, U, he⟩
    unfold LocalizedAt at he
    push Not at he
    obtain ⟨j, hj, hbad⟩ := he
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
      ⟨Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩, τ, hx τ, U, hbad⟩⟩
  · refine (Finset.sum_le_sum fun j hj => hpat.pair_failure hμ hρ hs hsβ hp ha
      (Finset.mem_erase.mp hj).1.symm ht ht' h M).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => pow_nonneg h0 _)]
    exact ENNReal.ofReal_le_ofReal (sum_radius_le hp _ h0 hb)

end Mbl.Localization
