module

public import Mbl.Localization.Entanglement.ChoiTime

/-!
# Common late times across many cuts

The tensor factors may vary with the cut. A direct union estimate
controls the failure set for every finite family, with explicit dependence
on the dimensions and number of choices.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


variable {I P κ : Type*} [Fintype I] [DecidableEq I] [Fintype P] [Fintype κ]
    {s : I → κ} {E : I → ℝ} {U H : Matrix I I ℂ} {q : ℕ}

omit [DecidableEq I] in
lemma cut_dims {L R : Type*} [Fintype L] [Fintype R] [Nonempty L] [Nonempty R]
    (e : I ≃ L × R) :
    (Fintype.card L : ℝ)^2 + (Fintype.card R : ℝ)^2 ≤ 2*(Fintype.card I : ℝ)^2 := by
  rw [Fintype.card_congr e, Fintype.card_prod, two_mul]
  exact add_le_add
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)) _)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
      (Nat.le_mul_of_pos_left _ Fintype.card_pos)) _)

variable {L R : P → Type*}
    [∀ p, Fintype (L p)] [∀ p, Fintype (R p)]
    [∀ p, DecidableEq (L p)] [∀ p, DecidableEq (R p)]
    [∀ p, Nonempty (L p)] [∀ p, Nonempty (R p)]

/-- Uniform entropy and approximation bounds for any finite family
of tensor factorizations of the same Hamiltonian. -/
theorem choi_cuts (e : ∀ p, I ≃ L p × R p) (hu : U ∈ unitary (Matrix I I ℂ))
    (he : coords U H = realDiag E) (h : Nonresonance.TraceRelations s E)
    (hq : 0 < q) (hk : Fintype.card κ ≤ q) :
    upperDensity {t | ¬ ∀ p, Spread (reindex (e p) (e p) (propagator H (-t))) (cutCost q)} ≤
      (Fintype.card P : ℝ) * (2 * (Fintype.card I : ℝ)^2) * Real.exp (-(q:ℝ)) := by
  let F := fun p => {t | ¬ Spread (reindex (e p) (e p) (propagator H (-t))) (cutCost q)}
  refine (upperDensity_mono ?_).trans ((upperDensity_biUnion univ F).trans ?_)
  · intro t ht
    obtain ⟨p,hp⟩ := not_forall.mp ht
    exact Set.mem_iUnion₂.mpr ⟨p,mem_univ _,hp⟩
  · refine (sum_le_sum fun p _ => (choi_exceptional (e p) hu he h hq hk).trans
      (mul_le_mul_of_nonneg_right (cut_dims (e p)) (Real.exp_pos _).le)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]

theorem Spread.mono {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {Y : Matrix (A × B) (A × B) ℂ} {C C' : ℝ}
    (h : Spread Y C) (hc : C ≤ C') :
    Spread Y C' := by
  have hd : 0 ≤ cutSize A B := by unfold cutSize; positivity
  exact ⟨h.unitary,h.positive.trans_le hc,h.bound.trans (div_le_div_of_nonneg_right hc hd)⟩

/-- Choose a moment order which compensates for both the dimension
and the number of cuts. A larger loss in the effective dimension is allowed. -/
theorem choi_common (e : ∀ p, I ≃ L p × R p) (hu : U ∈ unitary (Matrix I I ℂ))
    (he : coords U H = realDiag E) (h : Nonresonance.TraceRelations s E)
    (hq : 0 < q) (hk : Fintype.card κ ≤ q) {C u : ℝ} (hc : cutCost q ≤ C)
    (hd : (Fintype.card P : ℝ) * (2 * (Fintype.card I : ℝ)^2) ≤ Real.exp ((q:ℝ)-u)) :
    upperDensity {t | ¬ ∀ p, Spread (reindex (e p) (e p) (propagator H (-t))) C} ≤
      Real.exp (-u) := by
  refine (upperDensity_mono ?_).trans ((choi_cuts e hu he h hq hk).trans ?_)
  · exact fun _ ht hx => ht (fun p => (hx p).mono hc)
  · refine (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, sub_add_eq_add_sub, add_neg_cancel, zero_sub]

end Mbl.Localization.Entanglement
