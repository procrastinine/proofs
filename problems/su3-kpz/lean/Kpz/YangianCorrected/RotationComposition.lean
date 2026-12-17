import Kpz.YangianCorrected.RotationScale

/-!
# Propagating the error through overlapping windows

The discrepancy at the last site is a difference of two short
discrepancies. The only additional term comes from changing the
register spin in the quadratic polynomial.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Rotation

open Fundamental Fundamental.Braid PowerSeries Cartesian
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {s p : ℕ} {z : ℂ} {K D b : ℝ}
open Metric

variable {R Q Y T : Cartesian A} {U V P : Aˣ}

lemma turn_difference (S R Q : Cartesian A) :
    turn S (turn S Q) - turn R (turn R Q) =
      turn (S-R) (turn S Q) + turn R (turn (S-R) Q) := by
  rw [turn_sub,turn_sub,map_sub]
  abel

lemma leading_difference (S R Q : Cartesian A) (z : ℂ) :
    leading S Q z - leading R Q z =
      (2*z) • turn (S-R) Q -
      (2*z^2) • (turn (S-R) (turn S Q) + turn R (turn (S-R) Q)) := by
  rw [← turn_difference,turn_sub,smul_sub,smul_sub,leading,leading]
  abel

lemma leading_difference_le (hR : ‖R‖ ≤ 1) (hD : 1 ≤ D)
    (hP : Bounded P D) (hz : ‖z‖ ≤ 1) (Q : Cartesian A) :
    ‖leading R Q z - leading (act P R) Q z‖ ≤
      20 * D^2 * ‖act P R - R‖ * ‖Q‖ := by
  have hc := (hP.action R).trans (mul_le_of_le_one_right (sq_nonneg _) hR)
  have h₂ : ‖2*z‖ ≤ 2 := by rw [norm_mul,Complex.norm_ofNat];linarith
  have h₃ : ‖2*z^2‖ ≤ 2 := by
    rw [norm_mul,Complex.norm_ofNat,norm_pow]
    linarith [pow_le_one₀ (norm_nonneg _) hz (n:=2)]
  let Y := act P R - R
  have h₁ : ‖turn Y Q‖ ≤ 2*‖Y‖*‖Q‖ := cross_bound ..
  have ha : ‖turn Y (turn (act P R) Q)‖ ≤ 2*‖Y‖ * (2*D^2*‖Q‖) := by
    refine (cross_bound ..).trans ?_
    refine mul_le_mul_of_nonneg_left ((cross_bound ..).trans ?_) (by positivity)
    gcongr
  rw [norm_sub_rev,leading_difference]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_smul]
  refine (add_le_add (mul_le_mul h₂ h₁ (norm_nonneg _) (by norm_num))
    (mul_le_mul h₃ ((norm_add_le ..).trans (add_le_add ha ((turn_le hR _).trans
      (mul_le_mul_of_nonneg_left h₁ (by norm_num))))) (norm_nonneg _) (by norm_num))).trans ?_
  have hh : 1 ≤ D^2 := one_le_pow₀ hD
  change _ ≤ 20 * D^2 * ‖Y‖ * ‖Q‖
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (norm_nonneg Y)) (norm_nonneg Q)]

lemma discrepancy_step (U V P : Aˣ) (T X Q Y : Cartesian A) (z : ℂ) (s : ℕ)
    (hf : act (U⁻¹*P) Q = Q) :
    discrepancy s T (Y+Q) (V*(U⁻¹*P)) z =
      discrepancy s T Y P z +
      (act (U⁻¹*P) (discrepancy s T (X+Q) V z - discrepancy s T X U z) +
       (leading (normal s T) Q z - leading (act (U⁻¹*P) (normal s T)) Q z)) := by
  rw [discrepancy,discrepancy,discrepancy,discrepancy,
    ← mul_assoc,change_mul,change_quotient,← act_mul,leading_add,leading_add]
  have he := act_leading (U⁻¹*P) (normal s T) Q z
  rw [hf] at he
  simp only [map_sub,map_add,map_smul,smul_add,smul_sub,he]
  abel

lemma normal_change (_hs : 0 < s) (hP : Bounded P D) (hc : Conserves P T Y)
    (hD : 1 ≤ D) :
    ‖act P (normal s T) - normal s T‖ ≤ 2 * D^2 * ‖Y‖ / s := by
  rw [norm_sub_rev,normal,map_smul,← smul_sub,norm_smul,norm_inv,
    Complex.norm_natCast,← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ((hP.change_le hc).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ (n:=2) hD]) (norm_nonneg _)

lemma compose_bound (hs : 0 < s) (hD : 1 ≤ D) (hK : 0 ≤ K) (hb : 1 ≤ b)
    (hB : Bounded (U⁻¹*P) D) (hc : Conserves (U⁻¹*P) T Y)
    (hf : act (U⁻¹*P) Q = Q) (hT : ‖normal s T‖ ≤ 1)
    (hY : ‖Y‖ ≤ b*K) (hQ : ‖Q‖ ≤ K) (hz : ‖z‖ ≤ 1)
    {X : Cartesian A}
    (hu : ‖discrepancy s T X U z‖ ≤ 800*K^2/s)
    (hv : ‖discrepancy s T (X+Q) V z‖ ≤ 800*K^2/s) :
    ‖discrepancy s T (Y+Q) (V*(U⁻¹*P)) z‖ ≤
      ‖discrepancy s T Y P z‖ + 1640 * D^4 * b * K^2 / s := by
  have hd := zero_le_one.trans hD
  have hd' := zero_le_one.trans hb
  have h₁ := (normal_change hs hB hc hD).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by positivity)) (by positivity))
  rw [discrepancy_step U V P T X Q Y z s hf]
  refine (norm_add_le ..).trans (add_le_add le_rfl ((norm_add_le ..).trans ?_))
  refine (add_le_add ((hB.action _).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le ..).trans (add_le_add hv hu)) (sq_nonneg _)))
    ((leading_difference_le hT hD hB hz Q).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) hQ
        (norm_nonneg _) (by positivity)))).trans ?_
  have h₂ : 1 ≤ D^2*b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) hb
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg K)
  have hh : (0:ℝ) < s := by positivity
  field_simp
  linarith only [h₃]

end Kpz.Yangian.Corrected.Symmetric.Rotation

