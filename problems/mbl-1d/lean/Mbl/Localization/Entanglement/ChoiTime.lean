module

public import Mbl.Localization.Entanglement.SpectralCut
public import Mbl.Localization.Entanglement.ChoiVariance
public import Mbl.Localization.Entanglement.Approximation

/-!
# The entropy and approximation rank of the propagator

For any specified tensor factorization the sector traces impose only a
small additive cost in the bound on the largest squared Schmidt coefficient.
Both a min-entropy bound and a lower bound on the number of product terms
in any approximation follow on the same set of times.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


variable {I L R κ : Type*} [Fintype I] [Fintype L] [Fintype R] [Fintype κ]
    [DecidableEq I] [DecidableEq L] [DecidableEq R] [Nonempty L] [Nonempty R]
    {s : I → κ} {E : I → ℝ} {U H : Matrix I I ℂ} {q : ℕ}

/-- Dimension of the smaller of the two factors. -/
def cutSize (L R : Type*) [Fintype L] [Fintype R] :=
  min (Fintype.card L : ℝ) (Fintype.card R : ℝ)

/-- Loss in effective dimension at moment order q. -/
def cutCost (q : ℕ) : ℝ := (4*Real.exp 1 + 2)*q

lemma cutSize_pos (L R : Type*) [Fintype L] [Fintype R] [Nonempty L] [Nonempty R] :
    0 < cutSize L R := by unfold cutSize; positivity

lemma cutCost_pos (hq : 0 < q) : 0 < cutCost q := by unfold cutCost; positivity

/-- For any Hamiltonian satisfying the trace relation hypothesis, the
normalized Choi vector rarely has a large Schmidt coefficient. -/
theorem choi_tail (e : I ≃ L × R) (hu : U ∈ unitary (Matrix I I ℂ))
    (he : coords U H = realDiag E) (h : Nonresonance.TraceRelations s E)
    (hq : 0 < q) (hk : Fintype.card κ ≤ q) :
    upperDensity {t | cutCost q / cutSize L R ≤
      ‖choi (reindex e e (propagator H (-t)))‖^2} ≤
      ((Fintype.card L : ℝ)^2 + (Fintype.card R : ℝ)^2) * Real.exp (-(q:ℝ)) := by
  let V := (cutSize L R)⁻¹
  have hv : 0 < V := inv_pos.mpr (cutSize_pos L R)
  have hl : (Fintype.card L : ℝ)⁻¹ ≤ V := by
    simpa only [one_div] using one_div_le_one_div_of_le (cutSize_pos L R) (min_le_left _ _)
  have hr : (Fintype.card R : ℝ)⁻¹ ≤ V := by
    simpa only [one_div] using one_div_le_one_div_of_le (cutSize_pos L R) (min_le_right _ _)
  have hp : (Fintype.card (L × R):ℝ)⁻¹ ≤ V := by
    refine le_trans ?_ hl
    have hc : Fintype.card L ≤ Fintype.card (L × R) := by
      rw [Fintype.card_prod]
      exact Nat.le_mul_of_pos_right _ Fintype.card_pos
    simpa only [one_div] using one_div_le_one_div_of_le
      (show (0:ℝ) < Fintype.card L by positivity) (Nat.cast_le.mpr hc)
  have hu' := reindex_unitary e hu
  have ht := (slice_orthogonal_weight hu').tail (reindex_relations e h) hv
    ((choi_left hu').trans (smul_le_smul_of_nonneg_right hl PosSemidef.one.nonneg))
    ((choi_right hu').trans (smul_le_smul_of_nonneg_right hr PosSemidef.one.nonneg))
    hv.le (fun _ => hp) hq
  simp only [Fintype.card_prod, ← sq, Nat.cast_pow] at ht
  refine (upperDensity_mono ?_).trans ht
  intro t htime
  simp only [Set.mem_ofPred_eq, choi_wave e hu he] at htime ⊢
  refine le_trans ?_ htime
  rw [cutCost, div_eq_mul_inv]
  change 2*(Real.exp 1 * (2*(q:ℝ)*V) + (Fintype.card κ:ℝ)*V) ≤ _ * V
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk) hv.le]

omit [DecidableEq L] [Nonempty L] [Nonempty R] in
lemma op_sq_pos {Y : Matrix L R ℂ} (hy : frobSq Y = 1) : 0 < ‖Y‖^2 := by
  have hne : Y ≠ 0 := by
    intro h0
    simp [h0, frobSq] at hy
  exact pow_pos (norm_pos_iff.mpr hne) _

omit [DecidableEq L] [Nonempty L] [Nonempty R] in
lemma minEntropy_lower {Y : Matrix L R ℂ} (hy : frobSq Y = 1)
    {C d : ℝ} (hc : 0 < C) (hd : 0 < d) (hb : ‖Y‖^2 ≤ C/d) :
    Real.log d - Real.log C ≤ minEntropy Y := by
  have h := Real.log_le_log (op_sq_pos hy) hb
  rw [Real.log_div hc.ne' hd.ne'] at h
  unfold minEntropy
  linarith

/-- A single certificate gives both the entropy lower bound and a rank
lower bound for every approximation by product operators. -/
structure Spread (Y : Matrix (L × R) (L × R) ℂ) (C : ℝ) : Prop where
  unitary : Y ∈ _root_.unitary (Matrix (L × R) (L × R) ℂ)
  positive : 0 < C
  bound : ‖choi Y‖^2 ≤ C / cutSize L R

variable {Y : Matrix (L × R) (L × R) ℂ} {C : ℝ}

theorem Spread.entropy (hy : Spread Y C) :
    Real.log (cutSize L R) - Real.log C ≤ minEntropy (choi Y) :=
  minEntropy_lower (choi_unit hy.unitary) hy.positive (cutSize_pos L R) hy.bound

theorem Spread.approximation {J : Type*} [Fintype J] (hy : Spread Y C)
    (A : J → Matrix L L ℂ) (B : J → Matrix R R ℂ) {ε : ℝ}
    (herr : hsSq (Y - ∑ j, A j ⊗ₖ B j) ≤ ε^2) :
    (1 - ε^2) * cutSize L R / C ≤ (Fintype.card J : ℝ) := by
  have ht := ((sub_le_sub_left herr 1).trans (choi_rank hy.unitary A B)).trans
    (mul_le_mul_of_nonneg_left hy.bound (Nat.cast_nonneg _))
  rw [← mul_div_assoc] at ht
  exact (div_le_iff₀ hy.positive).mpr ((le_div_iff₀ (cutSize_pos L R)).mp ht)

/-- The same time set works for every approximation, even when its
terms and precision are chosen after observing the evolved system. -/
theorem choi_exceptional (e : I ≃ L × R) (hu : U ∈ unitary (Matrix I I ℂ))
    (he : coords U H = realDiag E) (h : Nonresonance.TraceRelations s E)
    (hq : 0 < q) (hk : Fintype.card κ ≤ q) :
    upperDensity {t | ¬ Spread (reindex e e (propagator H (-t))) (cutCost q)} ≤
      ((Fintype.card L : ℝ)^2 + (Fintype.card R : ℝ)^2) * Real.exp (-(q:ℝ)) := by
  refine (upperDensity_mono ?_).trans (choi_tail e hu he h hq hk)
  intro t ht
  exact le_of_not_ge fun hb => ht ⟨evolution_unitary e hu he t,cutCost_pos hq,hb⟩

end Mbl.Localization.Entanglement
