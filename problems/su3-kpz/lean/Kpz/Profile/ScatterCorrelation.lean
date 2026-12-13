import Kpz.Profile.ScatterBlock
import Kpz.Profile.ScatterBounds

/-!
# Charge correlations through polynomially many interchanges

The hypotheses are local matrix tests for each gate, the initial and
final coherent errors, and separated rapidities. The estimates for the
entire remaining permutation follow from the degree of its factorization.
In particular, neither smoothness of the final map nor a uniform bound
on its derivatives is required.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.Rows.Gate Kpz.Profile.Interchange
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d ι : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {ν : α → Measure (Plane d)}
  [∀ i, IsProbabilityMeasure (ν i)] {s : α → RowLabel} {I R L M : List α}
  {q : Matrix d d ℂ} {K N : ℝ} {A H : Matrix ι ι ℂ}

/-- Explicit comparison scale for any list with at most m² interchanges. -/
def correlationRate (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]
    (m : ℕ) (K N : ℝ) :=
  9 * comparisonConstant d ^ 3 * (1 + (m : ℝ)) ^ 14 * K ^ 15 * N ^ (-(1 : ℝ) / 6)

lemma correlation_scale (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]
    {m n : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (hn : n ≤ m ^ 2) :
    (3 + 6 * (n : ℝ)) * comparisonBound d m K ^ 3 * N ^ (-(1 : ℝ) / 6) ≤
      correlationRate d m K N := by
  have h₀ := zero_le_one.trans hK
  have h₁ := zero_le_one.trans hN
  have hb := zero_le_one.trans (comparison_bounds d m hK).1
  have h₂ : (n : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hn
  calc
    _ ≤ (9 * (1 + (m : ℝ)) ^ 2) * comparisonBound d m K ^ 3 * N ^ (-(1 : ℝ) / 6) := by
      gcongr
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    _ = _ := by unfold comparisonBound correlationRate; ring

variable (C : Coherent ι (α → Plane d) (Measure.pi ν))
  {G : List (Interchange ι (α → Plane d) (Measure.pi ν))}

/-- An endpoint observable is represented by a single matrix on the
quantum register. Its squared residual is tested before any scattering. -/
def Endpoint (s : α → RowLabel) (q : Matrix d d ℂ) (K N : ℝ) (L : List α)
    (A : Matrix ι ι ℂ) : Prop :=
  C.errorSq A (fun p => (charge s q L p : ℂ)) ≤ amplitude (Fintype.card α) K ^ 2 / N

lemma Endpoint.bound (h : Endpoint C s q K N L A) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    C.errorSq A (fun p => (charge s q L p : ℂ)) ≤
      comparisonBound d (Fintype.card α) K ^ 2 / N := by
  have h₀ := zero_le_one.trans hK
  exact le_trans h (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by unfold amplitude; positivity)
      (comparison_bounds d (Fintype.card α) hK).2.1 _) (zero_le_one.trans hN))

lemma charge_moment (hν : Invariant ν) (hs : Separated s L)
    (hK : 1 ≤ K) (hq : probeWeight q ≤ K) (hw : ∀ k ∈ L, (s k).r ≤ K) :
    (∫ p, charge s q L p ^ 2 ∂Measure.pi ν) ≤ comparisonBound d (Fintype.card α) K ^ 2 := by
  have h := charge_test_id hν hs q (L := L) (fun _ h => h)
  exact h.second_moment.trans (pow_le_pow_left₀ h.weight
    ((charge_amplitude hK hq hs hw).trans (comparison_bounds d _ hK).2.1) _)

lemma Stages.approximation (hν : Invariant ν) (hs : Separated s I)
    (h : Stages s I G R) (hL : L.Sublist I) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (hq : probeWeight q ≤ K) (hw : ∀ k ∈ I, (s k).r ≤ K) :
    ∀ pre J post, G = pre ++ J :: post →
      Approximable (Measure.pi ν) frameDistance (comparisonBound d (Fintype.card α) K)
        (N ^ (-(1 : ℝ) / 6)) (charge s q L ∘ (chain post).T) := by
  intro pre J post he
  have h' : Stages s I ((pre ++ [J]) ++ post) R := by simpa [he] using h
  obtain ⟨W, hp, ht⟩ := h'.tail
  exact charge_approximation hν (hs.perm hp) ht (chain post).cont
    (fun k hk => h.reorders.perm.mem_iff.mp (hL.subset hk)) (List.Pairwise.sublist hL hs)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _)
    (Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num))
    hK hq (fun k hk => hw k (hL.subset hk))

lemma gate_uniform (J : Interchange ι (α → Plane d) (Measure.pi ν)) {i j : α}
    (hK : 1 ≤ K) (hN : 1 ≤ N) (h : GateTests C J s i j K (K / N)) :
    C.displacement J frameDistance ≤ comparisonBound d (Fintype.card α) K / N := by
  have h₀ := zero_le_one.trans hK
  have h₁ := zero_le_one.trans hN
  refine (gate_displacement C J hK (by positivity) h).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (comparison_bounds d _ hK).2.2.1 h₁

/-- Any prescribed sequence of at most m² refactorizations, including
an empty sequence for the single-list second moment. -/
theorem stages_correlation (hν : Invariant ν) (hs : Separated s I)
    (h : Stages s I G R) (hlen : G.length ≤ Fintype.card α ^ 2)
    (hL : L.Sublist I) (hM : M.Sublist I) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (hq : probeWeight q ≤ K) (hw : ∀ k ∈ I, (s k).r ≤ K)
    (ha : Endpoint C s q K N L A) (hh : Endpoint C s q K N M H)
    (ht : ∀ J ∈ G, ∃ i j, GateTests C J s i j K (K / N)) :
    ‖tauA ((chain G).Uᴴ * A * (chain G).U * H) -
      ((∫ p, charge s q L ((chain G).T p) * charge s q M p ∂Measure.pi ν : ℝ) : ℂ)‖ ≤
      correlationRate d (Fintype.card α) K N := by
  have hl : Separated s L := List.Pairwise.sublist hL hs
  have hm : Separated s M := List.Pairwise.sublist hM hs
  have hc₁ := (charge_test_id hν hl q (L := L) fun _ h => h).cont
  have hc₂ := (charge_test_id hν hm q (L := M) fun _ h => h).cont
  refine le_trans ?_ (correlation_scale d hK hN hlen)
  refine C.product_rate G A H continuous_frameDistance (comparison_bounds d _ hK).1 hN
    hc₁ hc₂ (charge_moment hν hl hK hq (fun k hk => hw k (hL.subset hk)))
    (charge_moment hν hm hK hq (fun k hk => hw k (hM.subset hk)))
    (ha.bound C hK hN) (hh.bound C hK hN) (h.approximation hν hs hL hK hN hq hw) ?_
  intro J hJ
  obtain ⟨_, _, ht⟩ := ht J hJ
  exact gate_uniform C J hK hN ht

end Kpz.Profile.Scatter
