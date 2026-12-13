module

public import Mbl.LateTime.Invariant
public import Mbl.LateTime.Gradient

/-!
# Derivatives along phase differences

A permutation allows independent angles to parametrize correlated
phases. The derivative of each angle contributes with opposite signs
at two levels. The squared gradient can grow by a factor of at most four.
-/

@[expose] public section
noncomputable section

open UnitAddTorus Finset

namespace Mbl.LateTime

variable {ι : Type*} [Fintype ι] (p : Equiv.Perm ι)

omit [Fintype ι] in
lemma differences_add (x y : UnitAddTorus ι) :
    differences p (x+y) = differences p x + differences p y := by
  ext i
  simp only [differences, Pi.sub_apply, Pi.add_apply, Function.comp_apply]
  abel

omit [Fintype ι] in
lemma differences_turns (t : ℝ) (z : ι → ℝ) :
    differences p (turns t z) = turns t (fun i => z i - z (p i)) := by
  ext i
  simp [differences, turns, mul_sub]

namespace PhaseGradient

variable {f : UnitAddTorus ι → ℝ} {g : UnitAddTorus ι → ι → ℝ}

def differenceGradient (p : Equiv.Perm ι) (g : UnitAddTorus ι → ι → ℝ)
    (x u : UnitAddTorus ι) (i : ι) :=
  g (x + differences p u) i - g (x + differences p u) (p.symm i)

private lemma transpose_difference (v z : ι → ℝ) :
    (∑ i, v i * (z i - z (p i))) = ∑ i, (v i - v (p.symm i)) * z i := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  exact Fintype.sum_equiv p _ _ (fun i => by rw [Equiv.symm_apply_apply])

theorem difference (h : PhaseGradient f g) (x : UnitAddTorus ι) :
    PhaseGradient (fun u => f (x + differences p u)) (differenceGradient p g x) := by
  have hc : Continuous (fun u => x + differences p u) :=
    continuous_const.add (differences_continuous p)
  refine ⟨h.continuous.comp hc, ?_, fun u z => ?_⟩
  · refine continuous_pi fun i => ?_
    exact ((continuous_apply i).comp (h.continuous_gradient.comp hc)).sub
      ((continuous_apply (p.symm i)).comp (h.continuous_gradient.comp hc))
  simp_rw [differences_add, differences_turns, ← add_assoc]
  have hd := h.along (x + differences p u) (fun i => z i - z (p i))
  rw [transpose_difference p] at hd
  exact hd

theorem difference_bound {D : ℝ} (hg : ∀ x, ∑ i, g x i ^ 2 ≤ D) (x u : UnitAddTorus ι) :
    ∑ i, differenceGradient p g x u i ^ 2 ≤ 4 * D := by
  let y := x + differences p u
  have hsum : (∑ i, g y (p.symm i)^2) = ∑ i, g y i^2 :=
    Equiv.sum_comp p.symm (fun i => g y i ^ 2)
  calc
    _ ≤ ∑ i, (2 * g y i ^ 2 + 2 * g y (p.symm i) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      change (g y i - g y (p.symm i)) ^ 2 ≤ _
      nlinarith [sq_nonneg (g y i + g y (p.symm i))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
      linarith [hg y]

end PhaseGradient

end Mbl.LateTime
