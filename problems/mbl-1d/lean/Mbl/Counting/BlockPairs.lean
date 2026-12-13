module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Pairs of cuts retaining a bounded transfer

A tangent line to the square gives a lower bound for the expected
number of pairs of successful cuts. The bound is linear in the
individual cut probabilities, which lets it pass to the line without
assuming convergence of joint distributions of several transfers.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting

open Finset MeasureTheory
open scoped BigOperators

namespace Block

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {E : Fin m → Set Ω}

/-- The off-diagonal terms in the second moment of the number of
successful cuts. -/
def overlap (P : Measure Ω) (E : Fin m → Set Ω) (i j : Fin m) :=
  if i = j then 0 else P.real (E i ∩ E j)

private theorem second (hE : ∀ i, MeasurableSet (E i)) (z : ℝ) :
    2*z * (∑ i, P.real (E i)) - z^2 ≤ ∑ i, ∑ j, P.real (E i ∩ E j) := by
  let X (i : Fin m) := (E i).indicator (1 : Ω → ℝ)
  let Y (i j : Fin m) := (E i ∩ E j).indicator (1 : Ω → ℝ)
  have hi (i : Fin m) (_ : i ∈ univ) : Integrable (X i) P :=
    (integrable_const _).indicator (hE i)
  have hj (i j : Fin m) (_ : j ∈ univ) : Integrable (Y i j) P :=
    (integrable_const _).indicator ((hE i).inter (hE j))
  have hk (i : Fin m) (_ : i ∈ univ) : Integrable (fun x => ∑ j, Y i j x) P :=
    integrable_finsetSum _ (hj i)
  have hmul (i j : Fin m) (x : Ω) : X i x * X j x = Y i j x := by
    by_cases hai : x ∈ E i <;> by_cases haj : x ∈ E j <;>
      simp [X,Y,hai,haj]
  have ht : ∫ x, 2*z * (∑ i, X i x) - z^2 ∂P ≤ ∫ x, ∑ i, ∑ j, Y i j x ∂P := by
    refine integral_mono (((integrable_finsetSum _ hi).const_mul _).sub (integrable_const _))
      (integrable_finsetSum _ hk) ?_
    intro x
    change 2*z * (∑ i, X i x) - z^2 ≤ ∑ i, ∑ j, Y i j x
    have he : (∑ i, X i x)^2 = ∑ i, ∑ j, Y i j x := by
      rw [sq,sum_mul_sum]
      simp_rw [hmul]
    rw [← he]
    linarith [sq_nonneg ((∑ i, X i x)-z)]
  rw [integral_sub ((integrable_finsetSum _ hi).const_mul _) (integrable_const _),
    integral_const_mul,integral_finsetSum _ hi,integral_const,probReal_univ,one_smul,
    integral_finsetSum _ hk] at ht
  simp_rw [integral_finsetSum _ (hj _)] at ht
  simpa only [X,Y,integral_indicator_one (hE _),integral_indicator_one ((hE _).inter (hE _))]
    using ht

/-- No independence or joint-limit hypothesis on the successful cuts
is needed. The parameter z can be chosen using their limiting mean. -/
theorem pair_bound (hE : ∀ i, MeasurableSet (E i)) (z : ℝ) :
    (2*z-1) * (∑ i, P.real (E i)) - z^2 ≤ ∑ i, ∑ j, overlap P E i j := by
  have he (i j : Fin m) : overlap P E i j =
      P.real (E i ∩ E j) - if i = j then P.real (E i) else 0 := by
    by_cases h : i = j
    · subst j
      simp [overlap]
    · simp [overlap,h]
  simp_rw [he,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
  linarith [second (P := P) hE z]

/-- At least ε²/2 of the m² ordered pairs are available in expectation
once mε ≥ 2 and the expected number of successful cuts is at least mε. -/
theorem many_pairs {ε b : ℝ} (hm : 2 ≤ m * ε) (hb : m * ε ≤ b) :
    (m : ℝ)^2 * (ε^2/2) ≤ (2*(m*ε)-1)*b - (m*ε)^2 := by
  have hn : 0 ≤ (m : ℝ)*ε := by linarith
  linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 2*(m*ε)-1),
    mul_le_mul_of_nonneg_left hm hn]

end Block

end Mbl.Counting
