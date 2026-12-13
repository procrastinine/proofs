module

public import Quench.Protocol.RareOutcome

/-!
# Binary measurements of thermal states

A projection can act on an arbitrary part of a finite spin system.
The exponential error bound allows the auxiliary state to agree with
the alternative only on this projection.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Discrimination


open Protocol Protocol.State Complex
open scoped InnerProductSpace

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ σ τ : State J H} {P : H →ₗ[ℂ] H}

structure Test (P : H →ₗ[ℂ] H) : Prop where
  symm : P.IsSymmetric
  projects : ∀ x, P (P x) = P x

def elements (ρ σ : State J H) (P : H →ₗ[ℂ] H) (t : J × J) :=
  ⟪σ.basis t.2, P (ρ.basis t.1)⟫_ℂ

theorem Test.value (h : Test P) (x : H) :
    ⟪x, P x⟫_ℂ = (‖P x‖^2 : ℝ) := by
  rw [← h.projects x, ← h.symm, inner_self_eq_norm_sq_to_K, h.projects]
  simp

theorem Test.contraction (h : Test P) (x : H) : ‖P x‖ ≤ ‖x‖ := by
  by_cases hn : ‖P x‖ = 0
  · rw [hn]
    exact norm_nonneg _
  have hb := norm_inner_le_norm (𝕜 := ℂ) x (P x)
  rw [h.value, Complex.norm_of_nonneg (sq_nonneg _), sq] at hb
  exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))).mp hb

theorem Test.mean (h : Test P) (ρ : State J H) :
    ρ.expect P = ∑ j, ρ.weight j * ‖P (ρ.basis j)‖^2 := by
  simp only [State.expect, State.mean, h.value, ofReal_re]

theorem Test.nonnegative (h : Test P) (ρ : State J H) : 0 ≤ ρ.expect P := by
  rw [h.mean]
  exact sum_nonneg fun j _ => mul_nonneg (ρ.nonnegative _) (sq_nonneg _)

theorem Test.le_one (h : Test P) (ρ : State J H) : ρ.expect P ≤ 1 := by
  rw [h.mean, ← ρ.mass]
  apply sum_le_sum
  intro j _
  exact mul_le_of_le_one_right (ρ.nonnegative _) (pow_le_one₀ (norm_nonneg _)
    ((h.contraction _).trans_eq (ρ.basis.norm_eq_one _)))

theorem Test.rows (h : Test P) (ρ σ : State J H) (j : J) :
    ∑ k, ‖elements ρ σ P (j,k)‖^2 ≤ 1 := by
  simp only [elements, σ.basis.sum_sq_norm_inner_right]
  exact pow_le_one₀ (norm_nonneg _) ((h.contraction _).trans_eq (ρ.basis.norm_eq_one _))

theorem Test.start (h : Test P) (hρ : ρ.Faithful) (hσ : σ.Faithful) :
    (overlapPair hρ hσ).reading (elements ρ σ P) 0 = (ρ.expect P : ℂ) := by
  rw [GibbsPair.reading_zero, Fintype.sum_prod_type, h.mean]
  simp only [overlapPair, elements, mul_assoc, ← mul_sum, σ.basis.sum_inner_mul_inner,
    h.value, ofReal_sum, ofReal_mul]

theorem Test.finish (h : Test P) (hρ : ρ.Faithful) (hσ : σ.Faithful) :
    (overlapPair hρ hσ).rightMass (elements ρ σ P) = σ.expect P := by
  rw [GibbsPair.rightMass, Fintype.sum_prod_type, sum_comm, h.mean]
  simp only [overlapPair, elements, ← h.symm _ _, ← mul_sum, ρ.basis.sum_sq_norm_inner_left]

/-- A projection of probability at least one half in the auxiliary state
is exponentially visible in any other faithful state. -/
theorem Test.rare (h : Test P) (hρ : ρ.Faithful) (hσ : σ.Faithful)
    (hp : 1/2 ≤ ρ.expect P) :
    (1/16) * Real.exp (-(33 + 32 * ρ.relative σ)) ≤ σ.expect P := by
  rw [← h.finish hρ hσ, ← overlapPair_entropy hρ hσ]
  apply GibbsPair.rare_outcome _ (h.rows ρ σ)
  rw [h.start hρ hσ, Complex.norm_of_nonneg (h.nonnegative ρ)]
  exact hp

/-- A buffer whose cost in the observed expectation is at most one quarter
suffices at every separation. The error of the buffer is never subtracted
from an exponentially small lower bound. -/
theorem Test.total_error (h : Test P) (hρ : ρ.Faithful) (hτ : τ.Faithful)
    (hclose : |τ.expect P - σ.expect P| ≤ 1/4) :
    (1/16) * Real.exp (-(33 + 32 * τ.relative ρ)) ≤ ρ.expect P + (1-σ.expect P) := by
  by_cases hh : 1/2 ≤ τ.expect P
  · exact (h.rare hτ hρ hh).trans (le_add_of_nonneg_right (sub_nonneg.mpr (h.le_one σ)))
  have hD := (hρ.supported τ).relative_nonneg
  have hl : Real.exp (-(33 + 32 * τ.relative ρ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  linarith [(abs_le.mp hclose).1, h.nonnegative ρ]


open scoped ComplexConjugate

theorem Test.reverse (h : Test P) (hρ : ρ.Faithful) (hσ : σ.Faithful) :
    conj ((overlapPair hρ hσ).reading (elements ρ σ P) (1/2)) =
    (overlapPair hσ hρ).reading (elements σ ρ P) (1/2) := by
  simp only [GibbsPair.reading, Fintype.sum_prod_type, map_sum, overlapPair, elements,
    map_mul, conj_ofReal, inner_conj_symm, show (1:ℝ)-1/2 = 1/2 by norm_num]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  rw [h.symm, mul_comm (ρ.weight j ^ (1/2:ℝ))]

theorem Test.left_error (h : Test P) (hρ : ρ.Faithful) (hσ : σ.Faithful) :
    ‖(overlapPair hρ hσ).reading (elements ρ σ P) (1/2) - ρ.expect P‖ ^ 2 ≤
      ρ.relative σ := by
  have hh := (overlapPair hρ hσ).change_sq (h.rows ρ σ)
    (show (0:ℝ) ≤ 1/2 by norm_num) le_rfl
  rw [h.start hρ hσ, overlapPair_entropy, show (2:ℝ)*(1/2) = 1 by norm_num, one_mul] at hh
  exact hh

/-- An upper bound for the probability gap, using the same midpoint
amplitude in opposite orders. -/
theorem Test.gap (h : Test P) (hρ : ρ.Faithful) (hσ : σ.Faithful) :
    |ρ.expect P - σ.expect P| ^ 2 ≤ 2 * (ρ.relative σ + σ.relative ρ) := by
  let z := (overlapPair hρ hσ).reading (elements ρ σ P) (1/2)
  have hh : ‖z - σ.expect P‖^2 ≤ σ.relative ρ := by
    rw [← Complex.norm_conj, map_sub, conj_ofReal, show conj z = _ from h.reverse hρ hσ]
    exact h.left_error hσ hρ
  have ht := dist_triangle (ρ.expect P : ℂ) z (σ.expect P)
  simp only [dist_eq_norm] at ht
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs, norm_sub_rev _ z] at ht
  have he : ‖z - ρ.expect P‖ ^ 2 ≤ ρ.relative σ := h.left_error hρ hσ
  nlinarith only [hh, he, pow_le_pow_left₀ (abs_nonneg _) ht 2,
    sq_nonneg (‖z - ρ.expect P‖ - ‖z - σ.expect P‖)]

end Quench.Discrimination
end
