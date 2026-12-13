import Kpz.Profile.ScatterCorrelation
import Kpz.Profile.CoherentCost

/-!
# A polynomial comparison for two crossing blocks

For a list of m labels the trace cost differs from the classical
average by at most a dimension-dependent constant times
(1+m)¹⁴ K¹⁵ N⁻¹ᐟ⁶. Here K is a simultaneous bound on the probe,
the geometric parameters and the coefficients in the local coherent
error estimates. These assumptions involve single gates and endpoint
charges only. No quantum estimate on a long product is assumed.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.Rows.Gate Kpz.Profile.Interchange
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d ι : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {ν : α → Measure (Plane d)}
  [∀ i, IsProbabilityMeasure (ν i)] {s : α → RowLabel} {L M : List α}
  {q : Matrix d d ℂ} {K N : ℝ} {A H : Matrix ι ι ℂ} {T : (α → Plane d) → α → Plane d}

/-- The classical cost, in a manifestly nonnegative form. -/
def classicalCost (ν : α → Measure (Plane d)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : α → RowLabel) (q : Matrix d d ℂ) (L M : List α)
    (T : (α → Plane d) → α → Plane d) : ℝ :=
  (∫ p, (charge s q L (T p) - charge s q M p) ^ 2 ∂Measure.pi ν) / 2

lemma classicalCost_nonneg : 0 ≤ classicalCost ν s q L M T :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)

private lemma square_integral {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] (J : Interchange ι X μ)
    {f g : X → ℝ} (hl : Continuous f) (hm : Continuous g) :
    (∫ p, (f (J.T p) - g p) ^ 2 ∂μ) =
      (∫ p, f p ^ 2 ∂μ) + (∫ p, g p ^ 2 ∂μ) -
        2 * (∫ p, f (J.T p) * g p ∂μ) := by
  have ha : Integrable (fun p => f (J.T p) ^ 2) (μ) :=
    Coherent.integrable_cont ((hl.comp J.cont).pow 2)
  have hb : Integrable (fun p => g p ^ 2) (μ) :=
    Coherent.integrable_cont (hm.pow 2)
  have hc : Integrable (fun p => 2 * (f (J.T p) * g p)) (μ) :=
    Coherent.integrable_cont (continuous_const.mul ((hl.comp J.cont).mul hm))
  have he : (∫ p, f (J.T p) ^ 2 ∂μ) =
      ∫ p, f p ^ 2 ∂μ := J.integral (hl.pow 2)
  have hsquare (a b : ℝ) : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := by ring
  simp_rw [hsquare]
  have hab : Integrable (fun p => f (J.T p) ^ 2 + g p ^ 2) μ := ha.add hb
  rw [integral_sub hab hc, integral_add ha hb, integral_const_mul, he]

lemma classicalCost_eq (hν : Invariant ν) (hs : Separated s (L ++ M))
    (J : Interchange ι (α → Plane d) (Measure.pi ν)) (q : Matrix d d ℂ) :
    classicalCost ν s q L M J.T =
      ((∫ p, (charge s q L p) ^ 2 ∂Measure.pi ν) +
        (∫ p, (charge s q M p) ^ 2 ∂Measure.pi ν) -
        2 * (∫ p, charge s q L (J.T p) * charge s q M p ∂Measure.pi ν)) / 2 := by
  have hl := (charge_test_id hν hs q (L := L) (fun _ h => List.mem_append_left _ h)).cont
  have hm := (charge_test_id hν hs q (L := M) (fun _ h => List.mem_append_right _ h)).cont
  exact congrArg (· / 2) (square_integral J hl hm)

variable (C : Coherent ι (α → Plane d) (Measure.pi ν))

theorem single_correlation (hν : Invariant ν) (hs : Separated s L)
    (hK : 1 ≤ K) (hN : 1 ≤ N) (hq : probeWeight q ≤ K) (hw : ∀ k ∈ L, (s k).r ≤ K)
    (ha : Endpoint C s q K N L A) :
    ‖tauA (A * A) - ((∫ p, (charge s q L p) ^ 2 ∂Measure.pi ν : ℝ) : ℂ)‖ ≤
      correlationRate d (Fintype.card α) K N := by
  have he := stages_correlation C hν hs (Stages.nil L) (Nat.zero_le _)
    (List.Sublist.refl _) (List.Sublist.refl _) hK hN hq hw ha ha (by simp)
  simpa only [chain, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, id_eq, sq] using he

variable (J : α → α → Interchange ι (α → Plane d) (Measure.pi ν))

theorem block_correlation (hν : Invariant ν) (hs : Separated s (L ++ M))
    (hp : Reorders s (L ++ M) (M ++ L) T)
    (hK : 1 ≤ K) (hN : 1 ≤ N) (hq : probeWeight q ≤ K)
    (hw : ∀ k ∈ L ++ M, (s k).r ≤ K)
    (ha : Endpoint C s q K N L A) (hh : Endpoint C s q K N M H)
    (ht : ∀ i ∈ L, ∀ j ∈ M, GateTests C (J i j) s i j K (K / N)) :
    let U := (chain (block J L M)).U
    ‖tauA (Uᴴ * A * U * H) -
      ((∫ p, charge s q L (T p) * charge s q M p ∂Measure.pi ν : ℝ) : ℂ)‖ ≤
      correlationRate d (Fintype.card α) K N := by
  have h := block_stages J hs (fun i hi j hj => (ht i hi j hj).update)
  have hlen : (block J L M).length ≤ Fintype.card α ^ 2 := by
    rw [block_length, sq]
    exact Nat.mul_le_mul hs.nodup.of_append_left.length_le_card
      hs.nodup.of_append_right.length_le_card
  dsimp only
  rw [hp.unique hs h.reorders]
  refine stages_correlation C hν hs h hlen (List.sublist_append_left _ _)
    (List.sublist_append_right _ _) hK hN hq hw ha hh ?_
  intro G hG
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_block J hG
  exact ⟨i, j, ht i hi j hj⟩

/-- An explicit error for the real two-list cost. The permutation is
specified by its factorization property alone. -/
theorem block_cost (hν : Invariant ν) (hs : Separated s (L ++ M))
    (hp : Reorders s (L ++ M) (M ++ L) T)
    (hK : 1 ≤ K) (hN : 1 ≤ N) (hq : probeWeight q ≤ K)
    (hw : ∀ k ∈ L ++ M, (s k).r ≤ K)
    (ha : Endpoint C s q K N L A) (hh : Endpoint C s q K N M H)
    (ht : ∀ i ∈ L, ∀ j ∈ M, GateTests C (J i j) s i j K (K / N)) :
    |traceCost (chain (block J L M)).U A H - classicalCost ν s q L M T| ≤
      18 * comparisonConstant d ^ 3 * (1 + (Fintype.card α : ℝ)) ^ 14 *
        K ^ 15 * N ^ (-(1 : ℝ) / 6) := by
  have h := block_stages J hs (fun i hi j hj => (ht i hi j hj).update)
  have h₁ := single_correlation C hν (List.pairwise_append.mp hs).1 hK hN hq
    (fun k hk => hw k (List.mem_append_left _ hk)) ha
  have h₂ := single_correlation C hν (List.pairwise_append.mp hs).2.1 hK hN hq
    (fun k hk => hw k (List.mem_append_right _ hk)) hh
  have h₃ := block_correlation C J hν hs h.reorders hK hN hq hw ha hh ht
  rw [hp.unique hs h.reorders, classicalCost_eq hν hs]
  exact (traceCost_error h₁ h₂ h₃).trans_eq (by unfold correlationRate; ring)

end Kpz.Profile.Scatter
