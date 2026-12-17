import Kpz.ThermalState.Segments

/-!
# A left insertion in an ordinary Gibbs product

On removing the bond at a cut, an observable of the form `A * Aᴴ`
on the left gives a positive map. Its value at the identity is a
scalar Gibbs expectation, so its norm is independent of the length
of the interval that was integrated out.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {p a : ℕ} {L A X Y : Obs d n} {β : ℝ}

/-- The map on the correction when the observable precedes the cut. -/
def insertion (p : ℕ) (L : Obs d n) (β : ℝ) (A X : Obs d n) :=
  (normalizer L β)⁻¹ • ptrLeft
    ((weight L (β/2) * A)ᴴ * X * (weight L (β/2) * A)) p

omit [NeZero d] in
theorem insertion_before (hl : Before a L) (ha : Before a A) (hx : Before a X) :
    Before a (insertion p L β A X) := by
  have h := (hl.boltzmann (β/2)).mul ha
  exact (before_ptrLeft ((h.adjoint.mul hx).mul h) p).real _

omit [NeZero d] in
theorem insertion_sub (p : ℕ) (L : Obs d n) (β : ℝ) (A X Y : Obs d n) :
    insertion p L β A (X-Y) = insertion p L β A X - insertion p L β A Y := by
  rw [insertion, Matrix.mul_sub, Matrix.sub_mul, ptrLeft_sub, smul_sub, insertion, insertion]

omit [NeZero d] in
theorem insertion_smul (p : ℕ) (L : Obs d n) (β : ℝ) (A X : Obs d n) (c : ℝ) :
    insertion p L β A (c • X) = c • insertion p L β A X := by
  rw [← Complex.coe_smul, insertion, Matrix.mul_smul, Matrix.smul_mul,
    ptrLeft_smul, smul_comm, insertion, Complex.coe_smul]

theorem insertion_one (β : ℝ) (hL : Lᴴ = L) (hl : Before p L) (ha : Before p A) :
    insertion p L β A 1 = gibbs L β (A * Aᴴ) • (1 : Obs d n) := by
  rw [insertion, Matrix.mul_one, conjTranspose_mul, weight_conjTranspose _ _ hL,
    Matrix.mul_assoc, ← Matrix.mul_assoc (weight _ _), ← weight_add, add_halves,
    ptrLeft_cycle ha.adjoint, Matrix.mul_assoc]
  exact prefixState_before β hL hl (ha.mul ha.adjoint)

theorem insertion_nonneg (p : ℕ) (β : ℝ) (A : Obs d n) (hL : Lᴴ = L) (hx : 0 ≤ X) :
    0 ≤ insertion p L β A X :=
  smul_nonneg (inv_nonneg.mpr (normalizer_pos hL β).le)
    (ptrLeft_nonneg p (sandwich_nonneg hx _))

theorem insertion_mono (p : ℕ) (β : ℝ) (A : Obs d n) (hL : Lᴴ = L) (h : X ≤ Y) :
    insertion p L β A X ≤ insertion p L β A Y := by
  rw [← sub_nonneg, ← insertion_sub]
  exact insertion_nonneg p β A hL (sub_nonneg.mpr h)

theorem insertion_positive_norm (β : ℝ) (hL : Lᴴ = L) (hl : Before p L) (ha : Before p A)
    (hx : 0 ≤ X) {c : ℝ} (hc : 0 ≤ c) (hh : X ≤ c • (1 : Obs d n)) :
    ‖insertion p L β A X‖ ≤ c * ‖A‖^2 := by
  have hu := insertion_mono p β A hL hh
  rw [insertion_smul, insertion_one β hL hl ha] at hu
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg hu (insertion_nonneg p β A hL hx)).trans ?_
  rw [norm_smul, norm_smul, norm_one, mul_one, Real.norm_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ((norm_gibbs_le L _ β hL).trans ?_) hc
  exact (norm_mul_le _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose, sq])

theorem insertion_norm (β : ℝ) (hL : Lᴴ = L) (hl : Before p L) (ha : Before p A)
    (hx : Xᴴ = X) : ‖insertion p L β A X‖ ≤ 2 * ‖X‖ * ‖A‖^2 := by
  let I : Obs d n := ‖X‖ • (1 : Obs d n)
  have h₁ : 0 ≤ I := smul_nonneg (norm_nonneg _) zero_le_one
  have h₂ : 0 ≤ I-X := sub_nonneg.mpr (upper_of_norm hx le_rfl)
  have h₃ : I-X ≤ (2*‖X‖) • (1 : Obs d n) := by
    rw [two_mul, add_smul, sub_eq_add_neg]
    exact add_le_add le_rfl (neg_le.mp (lower_of_norm hx le_rfl))
  have h₄ : I ≤ (2*‖X‖) • (1 : Obs d n) :=
    smul_le_smul_of_nonneg_right (by linarith [norm_nonneg X]) zero_le_one
  have he : insertion p L β A X = insertion p L β A I - insertion p L β A (I-X) := by
    rw [insertion_sub]
    abel
  rw [he]
  exact (CStarAlgebra.norm_sub_le_max_of_nonneg (insertion_nonneg p β A hL h₁)
    (insertion_nonneg p β A hL h₂)).trans (max_le
      (insertion_positive_norm β hL hl ha h₁ (by positivity) h₄)
      (insertion_positive_norm β hL hl ha h₂ (by positivity) h₃))

end Kpz.ThermalState
