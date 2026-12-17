import Kpz.ThermalState.Restricted
import Kpz.ThermalState.Amplification

/-!
# Restoring a single bond

Two Hamiltonians differing on one bond have the same increments once
the first layer around that bond has been included. In a direct sum
of the two systems those increments commute with the off-diagonal
identity. This proves locality of the ratio of the two Gibbs weights
without any smallness assumption on inverse temperature.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Amplification

variable (η : Bond d) (j : Fin n) (S T : Finset (Fin n)) (t : ℝ)

/-- The correction taking the weight on `T` to the weight on `S`. -/
def correction :=
  weight (bondEnergy η S) t * weight (bondEnergy η T) (-t)

/-- Approximation using only bonds near the change. -/
def localCorrection (j : Fin n) (r : ℕ) :=
  weight (restricted η j.succ S r) t * weight (restricted η j.succ T r) (-t)

theorem localCorrection_full : localCorrection η S T t j n = correction η S T t := by
  rw [localCorrection, restricted_full, restricted_full, correction]

theorem correction_inverse : correction η T S t * correction η S T t = 1 := by
  rw [correction, correction, Matrix.mul_assoc, ← Matrix.mul_assoc (weight _ (-t)),
    weight_neg_mul, Matrix.one_mul, weight_mul_neg]

theorem localCorrection_inverse (r : ℕ) :
    localCorrection η T S t j r * localCorrection η S T t j r = 1 := by
  rw [localCorrection, localCorrection, Matrix.mul_assoc, ← Matrix.mul_assoc (weight _ (-t)),
    weight_neg_mul, Matrix.one_mul, weight_mul_neg]

theorem localCorrection_before (r : ℕ) :
    Before (j.succ.val+r+1) (localCorrection η S T t j r) :=
  ((restricted_before η j.succ S r).boltzmann _).mul
    ((restricted_before η j.succ T r).boltzmann _)

theorem localCorrection_after (r : ℕ) :
    After (j.succ.val-r) (localCorrection η S T t j r) :=
  ((restricted_after η j.succ S r).boltzmann _).mul
    ((restricted_after η j.succ T r).boltzmann _)

/-- A pair of restricted Hamiltonians, one on each summand. -/
def coupled (j : Fin n) (r : ℕ) (b : Bool) :=
  (-t) • restricted η j.succ (if b then T else S) r

theorem coupled_zero : direct (coupled η S T t j 0) = 0 := by
  have hz : coupled η S T t j 0 = 0 := by
    funext b
    rw [coupled, restricted_zero, smul_zero, Pi.zero_apply]
  rw [hz, map_zero]

/-- The common increments in the two summands give a layered evolution. -/
theorem correction_layers (he : ∀ k, k ≠ j → (k ∈ S ↔ k ∈ T)) :
    Layers (fun r => direct (coupled η S T t j r)) (corner (1 : Obs d (n+1)))
      (4 * |t| * ‖η.h‖) where
  step r := by
    rw [← map_sub]
    have hc : ∀ b, ‖(coupled η S T t j r - coupled η S T t j (r+1)) b‖ ≤
        |t| * (2 * ‖η.h‖) := by
      intro b
      rw [Pi.sub_apply, coupled, coupled, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_mul_of_nonneg_left (restricted_step_norm η j.succ _ _) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left (direct_norm _ (by positivity) hc)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  outer r := by
    rw [← map_sub]
    unfold Commute SemiconjBy
    rw [direct_corner, corner_direct, Matrix.mul_one, Matrix.one_mul]
    congr 1
    simp only [Pi.sub_apply, coupled, Bool.false_eq_true, ite_false, ite_true, ← smul_sub]
    rw [restricted_step_agree η S j T he]
  inner r := by
    rw [← map_sub]
    apply Commute.map
    unfold Commute SemiconjBy
    funext b
    simp only [Pi.mul_apply, Pi.sub_apply, coupled, ← smul_sub]
    exact (((restricted_comm η j.succ (if b then T else S) r).smul_left (-t)).smul_right (-t)).eq

theorem coupled_corner (r : ℕ) :
    imaginary (direct (coupled η S T t j r)) 1 (corner (1 : Obs d (n+1))) =
      corner (localCorrection η S T t j r) := by
  rw [imaginary_corner, Matrix.mul_one]
  simp only [coupled, Bool.false_eq_true, ite_false, ite_true, localCorrection, weight,
    ← smul_neg, neg_smul, one_smul, neg_neg]

theorem localCorrection_norm (he : ∀ k, k ≠ j → (k ∈ S ↔ k ∈ T)) (r : ℕ) :
    ‖localCorrection η S T t j r‖ ≤ 2 * localityFactor η t := by
  have hc := (correction_layers η j S T t he).bounded r
  rwa [coupled_zero, norm_zero, mul_zero, zero_add, coupled_corner, corner_norm,
    corner_norm, norm_one, one_mul] at hc

theorem correction_norm (he : ∀ k, k ≠ j → (k ∈ S ↔ k ∈ T)) :
    ‖correction η S T t‖ ≤ 2 * localityFactor η t := by
  rw [← localCorrection_full η j S T t]
  exact localCorrection_norm η j S T t he n

theorem localCorrection_sub (he : ∀ k, k ≠ j → (k ∈ S ↔ k ∈ T)) {r : ℕ} (hr : r ≤ n) :
    ‖localCorrection η S T t j r - correction η S T t‖ ≤ localityFactor η t * (1/2)^r := by
  have hc := (correction_layers η j S T t he).truncation hr
  rwa [coupled_zero, norm_zero, mul_zero, zero_add, coupled_corner, coupled_corner,
    localCorrection_full, corner_sub, corner_norm, norm_sub_rev, corner_norm, norm_one,
    one_mul] at hc

end Kpz.ThermalState
