module

public import Mbl.Counting.CorrectionLaw

/-!
# A conserved charge near a cut

The best correction to the measured charge retains the matrix entries
between states of equal energy. Its distance from the original charge
controls the tails of the transfer law at all times.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Finset Matrix Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H : Matrix K K ℂ}

/-- Distance to the commutant in normalized Hilbert–Schmidt norm. -/
def correctionCost (hH : H.IsHermitian) (M : Matrix K K ℂ) : ℝ :=
  Real.sqrt (hsSq M - plateau hH M)

theorem correctionCost_sq (hH : H.IsHermitian) (M : Matrix K K ℂ) :
    correctionCost hH M ^ 2 = hsSq M - plateau hH M := by
  obtain ⟨Q, _, he, _⟩ := plateau_best_approximation hH M
  exact Real.sq_sqrt (he ▸ hsSq_nonneg (M - Q))

theorem correction_projection (hH : H.IsHermitian) (M : Matrix K K ℂ) :
    correctionCost hH M =
      Real.sqrt (hsSq (M - invariantPart hH.eigenvectorUnitary hH.eigenvalues M)) := by
  have hq := invariantPart_commute hH.eigenvectorUnitary.property (coords_spectral hH) M
  rw [plateau_pythagoras hH.eigenvectorUnitary.property (coords_spectral hH) hq M, sub_self]
  simp [correctionCost, plateau, hsSq]

theorem correction_minimum (hH : H.IsHermitian) (M : Matrix K K ℂ) :
    IsLeast {d : ℝ | ∃ Q, Commute H Q ∧ d = Real.sqrt (hsSq (M - Q))}
      (correctionCost hH M) := by
  obtain ⟨Q, hQ, he, _⟩ := plateau_best_approximation hH M
  refine ⟨⟨Q, hQ, by rw [he]; rfl⟩, ?_⟩
  rintro d ⟨R, hR, rfl⟩
  exact Real.sqrt_le_sqrt (plateau_deficit_le hH hR M)

theorem correction_inf (hH : H.IsHermitian) (M : Matrix K K ℂ) :
    correctionCost hH M = sInf {d : ℝ | ∃ Q, Commute H Q ∧ d = Real.sqrt (hsSq (M - Q))} :=
  (correction_minimum hH M).csInf_eq.symm

theorem variance_le (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ) (t : ℝ) :
    variance P m H t ≤ 4 * correctionCost hH (charge P m) ^ 2 := by
  obtain ⟨Q, hQ, he, _⟩ := plateau_best_approximation hH (charge P m)
  have h := hsSq_sub_le (orbit H (charge P m - Q) t) (charge P m - Q)
  rw [hsSq_orbit hH, he, orbit_sub, orbit_eq_of_commute hH.isSelfAdjoint hQ,
    sub_sub_sub_cancel_right] at h
  rw [variance_eq hH hp, correctionCost_sq]
  linarith

private lemma tail_mul_le_variance (P : I → Matrix K K ℂ) (m : I → ℝ)
    (H : Matrix K K ℂ) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    a ^ 2 * tail P m (tracial K) (propagator H (-t)) a ≤ variance P m H t := by
  rw [tail, variance, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h0 : 0 ≤ joint P (tracial K) (propagator H (-t)) i j := joint_nonneg tracial_pos _ _ _
  split_ifs with hx
  · exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ ha hx 2).trans_eq (sq_abs _)) h0
  · rw [mul_zero]
    exact mul_nonneg (sq_nonneg _) h0

/-- On each sample where the correction costs at most d, the normalized
transfer exceeds the threshold R with at most this probability. -/
theorem correction_tail (hH : H.IsHermitian) (hp : Projective P) {m : I → ℝ}
    {σ R d : ℝ} (hd : correctionCost hH (charge P m) ≤ d)
    (hσ : 0 < σ) (hR : 0 < R) (t : ℝ) :
    tail P m (tracial K) (propagator H (-t)) (σ * R) ≤ 4 * d ^ 2 / (σ ^ 2 * R ^ 2) := by
  rw [← mul_pow, le_div_iff₀' (by positivity)]
  exact (tail_mul_le_variance _ _ _ _ (by positivity)).trans
    ((variance_le hH hp m t).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2) (by norm_num)))

end Mbl.Counting
