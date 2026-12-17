import Kpz.ThermalState.Ordinary

/-!
# Truncation after a left insertion

The map for ordinary products has the same exponential accuracy as
the one for the midpoint pairing. There is no normalization step here
because we will use the midpoint clustering estimate directly.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

namespace LocalCut
variable {p : ℕ} {H R A : Obs d n} {β M : ℝ} (U : LocalCut p H R β M)

/-- Exact insertion followed by transfer to the right. -/
def insert (A : Obs d n) := ordinary p H U.L R β U.E A

/-- The same transfer using a local approximation to the correction. -/
def localInsert (A : Obs d n) (r : ℕ) := ordinary p H U.L R β (U.piece r) A

omit [NeZero d] in
theorem localInsert_before (ha : Before p A) (r : ℕ) :
    Before (p+r) (U.localInsert A r) :=
  (insertion_before (U.cut.before.weaken (Nat.le_add_right _ _))
    (ha.weaken (Nat.le_add_right _ _)) ((U.piece_right r).adjoint.mul (U.piece_right r))).real _

theorem localInsert_norm (ha : Before p A) (r : ℕ) :
    ‖U.localInsert A r‖ ≤ M^4 * ‖A‖^2 := by
  rw [localInsert, ordinary, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr U.cut.ratio_pos.le)]
  have h := insertion_positive_norm β U.cut.left U.cut.before ha
    (show 0 ≤ (U.piece r)ᴴ * U.piece r from star_mul_self_nonneg _) (sq_nonneg M)
    (upper_sq (U.piece_control r).norm)
  exact (mul_le_mul (U.cut.inv_ratio_le U.pos U.controlled) h (norm_nonneg _)
    (sq_nonneg _)).trans_eq (by ring)

omit [NeZero d] in
theorem piece_sq_error (r : ℕ) :
    ‖(U.piece r)ᴴ * U.piece r - U.Eᴴ * U.E‖ ≤ 2 * M^2 * (1/2)^r := by
  have hm := U.pos
  have hh := (U.piece_control r).norm
  have hj := U.controlled.norm
  have hk := U.piece_error r
  have he : (U.piece r)ᴴ * U.piece r - U.Eᴴ * U.E =
      (U.piece r-U.E)ᴴ * U.piece r + U.Eᴴ * (U.piece r-U.E) := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose]
  calc
    _ ≤ M*(1/2)^r * M + M * (M*(1/2)^r) := by gcongr
    _ = _ := by ring

theorem localInsert_error (ha : Before p A) (r : ℕ) :
    ‖U.localInsert A r - U.insert A‖ ≤ 4 * M^4 * (1/2)^r * ‖A‖^2 := by
  have h : ((U.piece r)ᴴ * U.piece r - U.Eᴴ * U.E)ᴴ = (U.piece r)ᴴ * U.piece r - U.Eᴴ * U.E := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  rw [localInsert, insert, ordinary, ordinary, ← smul_sub, ← insertion_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr U.cut.ratio_pos.le)]
  refine le_trans (mul_le_mul (U.cut.inv_ratio_le U.pos U.controlled)
    (insertion_norm β U.cut.left U.cut.before ha h) (norm_nonneg _) (sq_nonneg _)) ?_
  have he := U.piece_sq_error r
  calc
    _ ≤ M^2 * (2 * (2 * M^2 * (1/2)^r) * ‖A‖^2) := by gcongr
    _ = _ := by ring

end LocalCut
end Kpz.ThermalState
