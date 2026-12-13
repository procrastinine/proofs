module

public import Mbl.Counting.PowerSquare
public import Mbl.Counting.PowerEnlargement

/-!
# The finite short-time averages and their angular derivatives

Averaging the adjoint action is a bounded linear map. Applying it to
the half-chain phase and its derivative expresses the angular cost
in a form whose remainder depends only on the change of the energy.
The same linear averaging rule implements doubling for both quantities.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open Mbl.LateTime

variable {K : Type*} [Fintype K] [DecidableEq K]
    {H M J : Matrix K K ℂ} {u : ℝ}

/-- Time average of the Heisenberg evolution, linear in the observable. -/
def average (H : Matrix K K ℂ) (u : ℝ) (X : Matrix K K ℂ) := mean (orbit H X) u

theorem average_smul (H : Matrix K K ℂ) (u : ℝ) (z : ℂ) (X : Matrix K K ℂ) :
    average H u (z • X) = z • average H u X := by
  simp only [average,mean,orbit,mixedOrbit,mul_smul_comm,smul_mul_assoc,
    intervalIntegral.integral_smul,smul_comm z]

private def averageMap (hH : H.IsHermitian) (u : ℝ) :
    Matrix K K ℂ →L[ℝ] Matrix K K ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := average H u
      map_add' := by
        intro X Y
        have he : orbit H (X+Y) = fun t => orbit H X t + orbit H Y t := by
          funext t
          simp only [orbit,mixedOrbit,mul_add,add_mul]
        rw [average,he,mean,intervalIntegral.integral_add
          ((orbit_continuous hH X).intervalIntegrable _ _)
          ((orbit_continuous hH Y).intervalIntegrable _ _),smul_add]
        rfl
      map_smul' := by
        intro r X
        rw [← Complex.coe_smul,average_smul,Complex.coe_smul]
        rfl }

/-- A family of phases averaged for time u before applying the compensating rotation. -/
def short (H M : Matrix K K ℂ) (u a : ℝ) := average H u (propagator M (-a))

/-- The angular derivative of the averaged family. -/
def slope (H M : Matrix K K ℂ) (u a : ℝ) :=
    (-Complex.I) • average H u (M*propagator M (-a))

/-- The time average after restoring the phase on the right. -/
def corrected (H M : Matrix K K ℂ) (u a : ℝ) :=
    short H M u a * propagator M a

/-- Local part of the angular derivative after the right rotation. -/
def rest (H M : Matrix K K ℂ) (u a : ℝ) :=
    mean (fun t => (orbit H M t-M) * (orbit H (propagator M (-a)) t * propagator M a)) u

theorem short_deriv (hH : H.IsHermitian) (M : Matrix K K ℂ) (u a : ℝ) :
    HasDerivAt (short H M u) (slope H M u a) a := by
  have hp : HasDerivAt (fun a => propagator M (-a))
      ((-Complex.I) • (M*propagator M (-a))) a := by
    have hd : HasDerivAt (propagator M)
        ((Complex.I • M) * propagator M (-a)) (-a) :=
      hasDerivAt_exp_smul_const' _ _
    have he := hd.scomp a (hasDerivAt_id' a).neg
    simpa only [Function.comp_def,smul_mul_assoc,neg_smul,one_smul]
      using he
  have hx := (averageMap hH u).hasFDerivAt.comp_hasDerivAt a hp
  rw [slope,← average_smul]
  exact hx

theorem short_continuous (hH : H.IsHermitian) (M : Matrix K K ℂ) (u : ℝ) :
    Continuous (short H M u) :=
  continuous_iff_continuousAt.mpr fun a => (short_deriv hH M u a).continuousAt

theorem slope_continuous (hH : H.IsHermitian) (M : Matrix K K ℂ) (u : ℝ) :
    Continuous (slope H M u) := by
  let : NormedAlgebra ℚ (Matrix K K ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hp : Continuous (fun a : ℝ => propagator M (-a)) :=
    NormedSpace.exp_continuous.comp (continuous_id.neg.smul continuous_const)
  have hx : Continuous (fun a : ℝ => M*propagator M (-a)) := continuous_const.mul hp
  exact (continuous_const (y := -Complex.I)).smul ((averageMap hH u).continuous.comp hx)

theorem average_bound (hH : H.IsHermitian) (hu : 0 < u) (X : Matrix K K ℂ) :
    ‖average H u X‖ ≤ ‖X‖ :=
  mean_interval_bound hu fun _ _ => (orbit_norm hH.isSelfAdjoint _ _).le

theorem short_bound [Nonempty K] (hH : H.IsHermitian) (hM : M.IsHermitian)
    (hu : 0 < u) (a : ℝ) : ‖short H M u a‖ ≤ 1 :=
  (average_bound hH hu _).trans_eq
    (CStarRing.norm_of_mem_unitary (propagator_unitary hM.isSelfAdjoint _))

theorem slope_bound (hH : H.IsHermitian) (hM : M.IsHermitian)
    (hu : 0 < u) (a : ℝ) : ‖slope H M u a‖ ≤ ‖M‖ := by
  rw [slope,norm_smul,norm_neg,Complex.norm_I,one_mul]
  exact (average_bound hH hu _).trans_eq
    (CStarRing.norm_mul_mem_unitary _ (propagator_unitary hM.isSelfAdjoint _))

/-- Removing the extensive term M times the corrected short average
leaves only the integrated change of M against the local phase product. -/
theorem slope_rest (hH : H.IsHermitian) (M : Matrix K K ℂ) (u a : ℝ) :
    Complex.I • (slope H M u a * propagator M a) =
      M * corrected H M u a + rest H M u a := by
  let P := propagator M (-a)
  let Q := propagator M a
  have hc := orbit_continuous hH (M*P)
  have hd := orbit_continuous hH P
  have he : rest H M u a = average H u (M*P)*Q - M * (average H u P*Q) := by
    have h₁ : Continuous (fun t => orbit H P t*Q) := hd.mul continuous_const
    have h₂ : Continuous (fun t => orbit H (M*P) t*Q) := hc.mul continuous_const
    have h₃ : Continuous (fun t => M*(orbit H P t*Q)) := continuous_const.mul h₁
    rw [average,average,← mean_mul_right hc,← mean_mul_right hd,
      ← mean_mul_left h₁,← mean_sub h₂ h₃]
    unfold rest
    congr 2
    funext t
    rw [orbit_mul hH.isSelfAdjoint,sub_mul,mul_assoc]
  rw [slope,smul_mul_assoc,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,he]
  change average H u (M*P)*Q = M * (average H u P*Q) + _
  abel

/-- The derivative cost after removing the harmless phase. -/
theorem slope_square (hH : H.IsHermitian) (hM : M.IsHermitian) (u a : ℝ) :
    hsSq (M*corrected H M u a + rest H M u a) = hsSq (slope H M u a) := by
  rw [← slope_rest hH,← Real.sqrt_inj (hsSq_nonneg _) (hsSq_nonneg _),
    smul_cost,Complex.norm_I,one_mul,hsSq_mul_unitary (propagator_unitary hM.isSelfAdjoint _)]

theorem current_square (hM : M.IsHermitian) (H J : Matrix K K ℂ) (u a : ℝ) :
    hsSq (J*corrected H M u a) = hsSq (J*short H M u a) := by
  rw [corrected,← mul_assoc,hsSq_mul_unitary (propagator_unitary hM.isSelfAdjoint _)]

/-- Finite averaging over a doubled interval is the mean of the
original average and its forward translate. -/
theorem average_double (hH : H.IsHermitian) (X : Matrix K K ℂ) (u : ℝ) :
    average H (2*u) X = doubled (propagator H u) (average H u X) := by
  have hc := orbit_continuous hH X
  have he (t : ℝ) : coords (star (propagator H u)) (orbit H X t) = orbit H X (u+t) := by
    simp only [coords,star_star,orbit,mixedOrbit,propagator_times,star_mul,mul_assoc]
  rw [average,doubled,average,← mean_coords hc]
  simp_rw [he]
  rw [mean,mean,mean,← smul_add,intervalIntegral.integral_comp_add_left,
    add_zero,intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 u) (hc.intervalIntegrable u (u+u)),← two_mul,
    show (1/2:ℂ) = ↑((2:ℝ)⁻¹) by simp,Complex.coe_smul,smul_smul,_root_.mul_inv_rev,mul_comm (u⁻¹)]

theorem short_double (hH : H.IsHermitian) (M : Matrix K K ℂ) (u a : ℝ) :
    short H M (2*u) a = doubled (propagator H u) (short H M u a) :=
  average_double hH _ _

theorem slope_double (hH : H.IsHermitian) (M : Matrix K K ℂ) (u a : ℝ) :
    slope H M (2*u) a = doubled (propagator H u) (slope H M u a) := by
  rw [slope,slope,← average_smul,← average_smul,average_double hH]

/-- Total cost at double time. Only the change of the second moment
of J requires spatial control. -/
theorem short_step (hH : H.IsHermitian) (hJ : J.IsHermitian)
    (M : Matrix K K ℂ) (u a : ℝ) :
    hsSq (slope H M (2*u) a) + hsSq (J*short H M (2*u) a) ≤
      hsSq (slope H M u a) + hsSq (J*short H M u a) +
      ‖tau (short H M u a * star (short H M u a) *
        (coords (propagator H u) (J^2)-J^2))‖/2 := by
  rw [short_double hH,slope_double hH,add_assoc]
  have hu := propagator_unitary hH.isSelfAdjoint u
  exact add_le_add (doubled_cost hu _) (doubled_current hu hJ _)

open ScaleDecay

theorem short_sq_le [Nonempty K] (hH : H.IsHermitian) (hM : M.IsHermitian)
    (hu : 0 < u) (a : ℝ) : hsSq (short H M u a) ≤ 1 :=
  (hsSq_le_sq_opNorm _).trans ((pow_le_pow_left₀ (norm_nonneg _)
    (short_bound hH hM hu a) 2).trans_eq (one_pow _))

theorem slope_integrable [Nonempty K] (hH : H.IsHermitian) (hM : M.IsHermitian)
    (hu : 0 < u) : Integrable (fun a => hsSq (slope H M u a)) angle := by
  refine Integrable.of_bound
    (hs_continuous.comp (slope_continuous hH M u)).aestronglyMeasurable
    (‖M‖^2) (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (hsSq_nonneg _)]
  exact (hsSq_le_sq_opNorm _).trans (pow_le_pow_left₀ (norm_nonneg _)
    (slope_bound hH hM hu a) 2)

/-- Weighted angle bound in terms of the actual short-time averages
in the two boxes and the squared angular derivative in the smaller one. -/
theorem short_angle [Nonempty K] {Q R L : Matrix K K ℂ} {h ε : ℝ}
    (hH : H.IsHermitian) (hM : M.IsHermitian) (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (hL : L.IsHermitian) (hc : Commute L R) (hu : 0 < u) (hh : |h| ≤ 1)
    (he : ∀ a, |a| ≤ u → ‖propagator M a*short H M u a -
      propagator R a*short Q R u a‖ ≤ ε) :
    (∫ a, hsSq (short H M u (a+h)-propagator L (-h)*short H M u a) ∂angle) ≤
      16 * (ε^2 + 4 * Real.exp (-u)) + 12*h^2 * (∫ a, hsSq (slope Q R u a) ∂angle) +
      8*h^2 * (‖M-(L+R)‖^2 + 2*‖M*L-L*M‖^2) :=
  enlarged_angle hM hL hR hc (short_continuous hH _ _) (slope_continuous hQ _ _)
    (short_deriv hQ _ _) (slope_integrable hQ hR hu) hu.le hh
    (short_sq_le hH hM hu) (short_sq_le hQ hR hu) he

end Mbl.Counting.Power
