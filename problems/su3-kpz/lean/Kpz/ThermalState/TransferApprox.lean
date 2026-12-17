import Kpz.ThermalState.TransferOrder

/-!
# Local approximation of the transferred observable

We truncate a boundary correction and then adjust the constant part of
the result to preserve normalization. The truncation error remains
exponentially small, and the adjustment does not enlarge the support.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {p a : ℕ} {H R A : Obs d n} {M β : ℝ}

/-- A cut with local approximations to its boundary correction. The
bounds are uniform in the lengths of the two subintervals. -/
structure LocalCut (p : ℕ) (H R : Obs d n) (β M : ℝ) where
  L : Obs d n
  E : Obs d n
  piece : ℕ → Obs d n
  cut : ThermalCut p H L R β E
  one_le : 1 ≤ M
  controlled : Controlled M E
  piece_control : ∀ r, Controlled M (piece r)
  piece_left : ∀ r, After (p-r) (piece r)
  piece_right : ∀ r, Before (p+r) (piece r)
  piece_error : ∀ r, ‖piece r - E‖ ≤ M * (1/2)^r
  piece_full : piece n = E

/-- Allowed norm of a normalized positive test. -/
def testBound (M : ℝ) := 8 * M^4

/-- The fraction common to every transferred test. -/
def commonMass (M : ℝ) := (testBound M)⁻¹

/-- A convenient majorant for the error after preserving normalization. -/
def transferError (M : ℝ) := 8 * M^4 * testBound M

/-- Positive left observable of mean one and bounded norm. -/
structure LeftTest (H : Obs d n) (β M : ℝ) (a : ℕ) (A : Obs d n) : Prop where
  before : Before a A
  nonneg : 0 ≤ A
  bounded : ‖A‖ ≤ testBound M
  mean : gibbs H β A = 1

omit [NeZero d] in
private theorem sandwich_sub_norm {E F : Obs d n} (hE : ‖E‖ ≤ M) (hF : ‖F‖ ≤ M)
    (A : Obs d n) : ‖Fᴴ * A * F - Eᴴ * A * E‖ ≤ 2 * M * ‖A‖ * ‖F-E‖ := by
  have hm := (norm_nonneg _).trans hE
  have he : Fᴴ * A * F - Eᴴ * A * E = (F-E)ᴴ * A * F + Eᴴ * A * (F-E) := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖(F-E)ᴴ‖ * ‖A‖ * ‖F‖ + ‖Eᴴ‖ * ‖A‖ * ‖F-E‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      all_goals exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _))
    _ ≤ ‖F-E‖ * ‖A‖ * M + M * ‖A‖ * ‖F-E‖ := by
      rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose]
      gcongr
    _ = _ := by ring

namespace LocalCut

variable (U : LocalCut p H R β M)

/-- Exact transfer to the right subsystem. -/
def full (A : Obs d n) := transfer p H U.L R β U.E A

/-- Transfer with the correction restricted to the radius-`r` neighbourhood. -/
def approx (A : Obs d n) (r : ℕ) := transfer p H U.L R β (U.piece r) A

/-- Real constant added to restore unit expectation. -/
def shift (A : Obs d n) (r : ℕ) := 1 - (gibbs R β (U.approx A r)).re

/-- The local transfer adjusted to have unit expectation. -/
def adjusted (A : Obs d n) (r : ℕ) := U.approx A r + U.shift A r • (1 : Obs d n)

omit [NeZero d] in
include U in
theorem pos : 0 < M := one_pos.trans_le U.one_le

omit [NeZero d] in
include U in
theorem error_pos : 0 < transferError M := by
  have hm := U.pos
  unfold transferError testBound
  positivity

theorem approx_error (hA : LeftTest H β M a A) (r : ℕ) :
    ‖U.approx A r - U.full A‖ ≤ transferError M / 2 * (1/2)^r := by
  let X := (U.piece r)ᴴ * A * U.piece r - U.Eᴴ * A * U.E
  have hp : Aᴴ = A := IsSelfAdjoint.of_nonneg hA.nonneg
  have hx : Xᴴ = X := by
    simp only [X, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hp,
      Matrix.mul_assoc]
  have hm := U.pos
  have hb := sandwich_sub_norm U.controlled.norm (U.piece_control r).norm A
  have hx' : ‖X‖ ≤ 2 * M * testBound M * (M*(1/2)^r) :=
    hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA.bounded (by positivity))
      (U.piece_error r) (norm_nonneg _) (by unfold testBound; positivity))
  rw [approx, full, transfer, transfer, ← smul_sub, ← prefixState_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr U.cut.ratio_pos.le)]
  refine le_trans (mul_le_mul (U.cut.inv_ratio_le hm U.controlled)
    (prefixState_norm β U.cut.left U.cut.before hx) (norm_nonneg _) (sq_nonneg _)) ?_
  calc
    _ ≤ M^2 * (2 * (2 * M * testBound M * (M * (1/2)^r))) := by gcongr
    _ = _ := by unfold transferError; ring

theorem shift_le (hA : LeftTest H β M a A) (r : ℕ) :
    |U.shift A r| ≤ transferError M / 2 * (1/2)^r := by
  have he : gibbs R β (U.full A) = 1 := (U.cut.expectation_transfer A).trans hA.mean
  have hz := (Complex.abs_re_le_norm _).trans
    ((norm_gibbs_le R (U.approx A r - U.full A) β U.cut.right).trans (U.approx_error hA r))
  rw [gibbs_sub, he, Complex.sub_re, Complex.one_re, abs_sub_comm] at hz
  exact hz

theorem adjusted_error (hA : LeftTest H β M a A) (r : ℕ) :
    ‖U.adjusted A r - U.full A‖ ≤ transferError M * (1/2)^r := by
  rw [adjusted, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]
  linarith [U.approx_error hA r, U.shift_le hA r]

theorem adjusted_mean (hA : LeftTest H β M a A) (r : ℕ) :
    gibbs R β (U.adjusted A r) = 1 := by
  have hp := U.cut.positive (U.piece r) hA.nonneg
  have hz : ((gibbs R β (U.approx A r)).re:ℂ) = gibbs R β (U.approx A r) :=
    gibbs_ofReal U.cut.right β (IsSelfAdjoint.of_nonneg hp).star_eq
  rw [adjusted, gibbs_add, gibbs_real_one U.cut.right, shift, Complex.ofReal_sub,
    Complex.ofReal_one, hz, add_comm, sub_add_cancel]

theorem adjusted_herm (hA : LeftTest H β M a A) (r : ℕ) :
    (U.adjusted A r)ᴴ = U.adjusted A r := by
  have hp : (U.approx A r)ᴴ = U.approx A r := IsSelfAdjoint.of_nonneg
    (U.cut.positive (U.piece r) hA.nonneg)
  rw [adjusted, conjTranspose_add, hp, conjTranspose_smul, star_trivial, conjTranspose_one]

omit [NeZero d] in
theorem adjusted_before (hA : LeftTest H β M a A) (ha : a ≤ p) (r : ℕ) :
    Before (p+r) (U.adjusted A r) := by
  have he := U.piece_right r
  have hw : Before (p+r) A := hA.before.weaken (by omega)
  exact ((prefixState_inside β (U.cut.before.weaken (Nat.le_add_right p r))
    ((he.adjoint.mul hw).mul he)).real _).add (Avoid.one.real _)

end LocalCut
end Kpz.ThermalState
