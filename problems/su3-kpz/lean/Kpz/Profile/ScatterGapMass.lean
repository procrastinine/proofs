import Kpz.Profile.ScatterGapTensors

/-!
# From spin derivatives to the mass of an adjoint tensor

The site trace of the tensor vanishes. Contracting a pair of indices
in the covariance identity therefore recovers each component as an
average of derivatives.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily

namespace Kpz.Profile.Scatter.Gap

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {S X : Tensor ι d}

def mass (X : Tensor ι d) : ℝ := ∑ i, ∑ j, hn (X i j)^2

lemma mass_nonneg (X : Tensor ι d) : 0 ≤ mass X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma entry_sq_le (X : Tensor ι d) (p : Index d) : hn (block X p)^2 ≤ mass X := by
  refine (single_le_sum (f := fun j => hn (X p.1 j)^2) (fun _ _ => sq_nonneg _)
    (mem_univ p.2)).trans ?_
  exact single_le_sum (f := fun i => ∑ j, hn (X i j)^2) (fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) (mem_univ p.1)

lemma entry_le (X : Tensor ι d) (p : Index d) : hn (block X p) ≤ Real.sqrt (mass X) :=
  (Real.le_sqrt (hn_nonneg _) (mass_nonneg _)).mpr (entry_sq_le _ _)

lemma mass_le {C : ℝ} (h : ∀ p, hn (block X p)^2 ≤ C) : mass X ≤ (d:ℝ)^2 * C := by
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h (i,j)).trans ?_
  rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, sq, mul_assoc]

end Kpz.Profile.Scatter.Gap
