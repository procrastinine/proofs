module

public import Mbl.LateTime.Measurement

/-!
# Sensitivity of the commutator to the phases

The Frobenius cost of a change in the phase matrix equals the
Euclidean distance of the phase coordinates. The corresponding
change in a state expectation is proportional to the square root
of the state's purity.
-/

@[expose] public section
noncomputable section

open Matrix UnitAddTorus
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma conjugation_change {U V : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hV : V ∈ unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    frobeniusNorm (coords U A - coords V A) ≤ 2 * ‖A‖ * frobeniusNorm (U - V) := by
  have he : coords U A - coords V A =
      star U * (A * (U - V)) + (star (U - V) * A) * V := by
    simp only [coords, star_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [he]
  apply (frobenius_add _ _).trans
  rw [frobenius_unitary_left _ (Unitary.star_mem hU), frobenius_unitary_right _ hV]
  apply (add_le_add (frobenius_mul_left _ _) (frobenius_mul_right _ _)).trans
  rw [frobenius_star]
  exact le_of_eq (by ring)

lemma commutator_change (X Y B : Matrix ι ι ℂ) :
    frobeniusNorm (commutator X B - commutator Y B) ≤ 2 * ‖B‖ * frobeniusNorm (X - Y) := by
  rw [show commutator X B - commutator Y B = (X - Y) * B - B * (X - Y) by
    rw [commutator, commutator, Matrix.sub_mul, Matrix.mul_sub]
    abel]
  apply (frobenius_sub _ _).trans
  apply (add_le_add (frobenius_mul_right _ _) (frobenius_mul_left _ _)).trans
  exact le_of_eq (by ring)

lemma commutator_op_bound (X B : Matrix ι ι ℂ) : ‖commutator X B‖ ≤ 2 * ‖X‖ * ‖B‖ := by
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  exact le_of_eq (by ring)

lemma square_change (X Y : Matrix ι ι ℂ) :
    frobeniusNorm (star X * X - star Y * Y) ≤ (‖X‖ + ‖Y‖) * frobeniusNorm (X - Y) := by
  rw [show star X * X - star Y * Y = star X * (X - Y) + star (X - Y) * Y by
    rw [star_sub, Matrix.mul_sub, Matrix.sub_mul]; abel]
  apply (frobenius_add _ _).trans
  apply (add_le_add (frobenius_mul_left _ _) (frobenius_mul_right _ _)).trans
  rw [norm_star, frobenius_star]
  exact le_of_eq (by ring)

omit [DecidableEq ι] in
lemma state_change (ρ X Y : Matrix ι ι ℂ) :
    |stateExpectation ρ X - stateExpectation ρ Y| ≤ frobeniusNorm ρ * frobeniusNorm (X - Y) := by
  rw [stateExpectation, stateExpectation, ← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
  exact (Complex.abs_re_le_norm _).trans (trace_frobenius _ _)

theorem phase_commutator_change (A B : Matrix ι ι ℂ) (x y : UnitAddTorus ι) :
    frobeniusNorm (speedSq (phaseConjugate A x) B - speedSq (phaseConjugate A y) B) ≤
      16 * ‖A‖ ^ 2 * ‖B‖ ^ 2 * frobeniusNorm (phaseMatrix x - phaseMatrix y) := by
  let X := phaseConjugate A x
  let Y := phaseConjugate A y
  have hx : ‖X‖ = ‖A‖ := coords_norm (phaseMatrix_unitary x) _
  have hy : ‖Y‖ = ‖A‖ := coords_norm (phaseMatrix_unitary y) _
  have hc := (commutator_change X Y B).trans (mul_le_mul_of_nonneg_left
    (conjugation_change (phaseMatrix_unitary x) (phaseMatrix_unitary y) A) (by positivity))
  apply (square_change (commutator X B) (commutator Y B)).trans
  apply (mul_le_mul (add_le_add (commutator_op_bound X B) (commutator_op_bound Y B))
    hc (frobenius_nonneg _) (by positivity)).trans
  rw [hx,hy]
  exact le_of_eq (by ring)

theorem phaseMeasurement_lipschitz (ρ A B : Matrix ι ι ℂ) (x y : UnitAddTorus ι) :
    |phaseMeasurement ρ A B x - phaseMeasurement ρ A B y| ≤
      16 * frobeniusNorm ρ * ‖A‖ ^ 2 * ‖B‖ ^ 2 * frobeniusNorm (phaseMatrix x - phaseMatrix y) := by
  apply (state_change _ _ _).trans
  apply (mul_le_mul_of_nonneg_left (phase_commutator_change A B x y) (frobenius_nonneg _)).trans
  exact le_of_eq (by ring)

theorem phaseMeasurement_bound (ρ : Matrix ι ι ℂ) {A B : Matrix ι ι ℂ}
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (x y : UnitAddTorus ι) :
    (phaseMeasurement ρ A B x - phaseMeasurement ρ A B y)^2 ≤
      256 * frobeniusNorm ρ ^ 2 * chordSq x y := by
  have hx := frobenius_nonneg ρ
  have hy := frobenius_nonneg (phaseMatrix x - phaseMatrix y)
  have hh := phaseMeasurement_lipschitz ρ A B x y
  have h' : |phaseMeasurement ρ A B x - phaseMeasurement ρ A B y| ≤
      16 * frobeniusNorm ρ * 1 ^ 2 * 1 ^ 2 * frobeniusNorm (phaseMatrix x - phaseMatrix y) := by
    exact hh.trans (by gcongr)
  have he := pow_le_pow_left₀ (abs_nonneg _) h' 2
  rw [sq_abs, mul_pow, phaseMatrix_difference] at he
  exact he.trans_eq (by ring)

end Mbl.LateTime
