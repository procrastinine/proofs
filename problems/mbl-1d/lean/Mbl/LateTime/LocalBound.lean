module

public import Mbl.LateTime.Fluctuation

/-!
# A local lower bound for the mean squared commutator

The spectral assumptions enter only through the identity for the
mean. The lower bound itself uses the first two commutators with the
Hamiltonian, with no eigenvalues, eigenvectors or system size in
the formula.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H U A B X : Matrix ι ι ℂ} {E : ι → ℝ} {D p : ℝ}

omit [DecidableEq ι] in
lemma normalized_fourth_le (X : Matrix ι ι ℂ) :
    normalizedTrace X ^ 4 ≤ (∑ i, ‖X i i‖ ^ 4) / (Fintype.card ι : ℝ) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [normalizedTrace]
  | inr h =>
    have hp : |normalizedTrace X| ≤ (∑ i, ‖X i i‖) / (Fintype.card ι : ℝ) := by
      rw [normalizedTrace, abs_div, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ))]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (Complex.abs_re_le_norm _).trans
        (by rw [trace]; exact norm_sum_le _ _)
    have hw : ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
    have hh := (convexOn_pow (𝕜 := ℝ) 4).map_sum_le (p := fun i => ‖X i i‖)
      (fun _ _ => by positivity) hw (fun i _ => norm_nonneg _)
    simp only [smul_eq_mul, ← div_eq_inv_mul, ← sum_div] at hh
    rw [← Even.pow_abs (by decide : Even 4)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hp _).trans hh

omit [DecidableEq ι] in
lemma varianceProduct_nonneg {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    0 ≤ varianceProduct X Y :=
  div_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (variance_nonneg hX i) (variance_nonneg hY i)) (by positivity)

/-- A sharper denominator that retains the norm of the product of the
first commutators. -/
def jointCost (H A B : Matrix ι ι ℂ) :=
  ‖commutator H A * star (commutator H B)‖ ^ 4 *
    ‖acceleration H A‖ ^ 2 * ‖acceleration H B‖ ^ 2

def localCost (H A B : Matrix ι ι ℂ) :=
  ‖acceleration H A‖ ^ 2 * ‖acceleration H B‖ ^ 2 * ‖speedSq H A‖ ^ 2 * ‖speedSq H B‖ ^ 2

lemma jointCost_le (H A B : Matrix ι ι ℂ) : jointCost H A B ≤ localCost H A B := by
  have hh := norm_mul_le (commutator H A) (star (commutator H B))
  rw [norm_star] at hh
  unfold jointCost localCost speedSq
  rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hh 4) (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  ring

theorem variance_product_bound (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    normalizedTrace (speedSq H A * speedSq H B) ^ 4 ≤
      jointCost H A B * varianceProduct (coords U A) (coords U B) := by
  have ht := normalized_fourth_le (coords U (speedSq H A * speedSq H B))
  rw [normalizedTrace,coords_trace hU] at ht
  refine ht.trans ?_
  rw [varianceProduct, ← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    speed_product_bound hU hE hA hB i) (by positivity)

/-- A uniform version in terms of any lower bound on the absolute
overlap and any upper bound on the denominator. -/
theorem local_uniform (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hp : 0 ≤ p) (h : p ≤ |normalizedTrace (speedSq H A * speedSq H B)|)
    (hd : jointCost H A B ≤ D) :
    2 * p^4 / D ≤ limitingTrace U A B := by
  have hv := varianceProduct_nonneg (coords_hermitian U hA) (coords_hermitian U hB)
  refine le_trans ?_ (trace_lower hU hA hB)
  by_cases hz : D = 0
  · rw [hz, div_zero]; positivity
  have hD := lt_of_le_of_ne ((by unfold jointCost; positivity : 0 ≤ jointCost H A B).trans hd) (Ne.symm hz)
  have hh := pow_le_pow_left₀ hp h 4
  rw [Even.pow_abs (by decide : Even 4)] at hh
  have hu := (hh.trans (variance_product_bound hU hE hA hB)).trans
    (mul_le_mul_of_nonneg_right hd hv)
  rw [div_le_iff₀ hD]
  linarith only [hu]

theorem joint_lower (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    2 * normalizedTrace (speedSq H A * speedSq H B)^4 / jointCost H A B ≤ limitingTrace U A B := by
  simpa only [Even.pow_abs (by decide : Even 4)] using
    local_uniform hU hE hA hB (abs_nonneg _) le_rfl le_rfl

theorem local_lower (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    2 * normalizedTrace (speedSq H A * speedSq H B)^4 / localCost H A B ≤ limitingTrace U A B := by
  simpa only [Even.pow_abs (by decide : Even 4)] using
    local_uniform hU hE hA hB (abs_nonneg _) le_rfl (jointCost_le H A B)

/-- The Cesàro lower bound for arbitrary Hermitian observables. If one
commutes with H, both sides are zero. -/
theorem otoc_local (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : Nonresonant E) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ L, HasMean (fun t => hsSq (orbit H A t * B - B * orbit H A t)) L ∧
      2 * normalizedTrace (speedSq H A * speedSq H B)^4 /
        (‖acceleration H A‖ ^ 2 * ‖acceleration H B‖ ^ 2 * ‖speedSq H A‖ ^ 2 * ‖speedSq H B‖ ^ 2)
        ≤ L :=
  ⟨_,commutator_trace hU hE h hA hB,local_lower hU hE hA hB⟩

end Mbl.LateTime
