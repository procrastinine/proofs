import Kpz.YangianCorrected.RotationAlgebra

/-!
# Stability of the quadratic rotation formula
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

variable {R : Cartesian A} {c w : ℂ}


lemma turn_le (hR : ‖R‖ ≤ 1) (X : Cartesian A) : ‖turn R X‖ ≤ 2*‖X‖ :=
  (cross_bound ..).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) hR) (norm_nonneg _))

omit [NormedAlgebra ℂ A] in
lemma radial_le (hR : ‖R‖ ≤ 1) (X : Cartesian A) : ‖radial R X‖ ≤ 3*‖X‖ := by
  have h (i : Fin 3) (Y : A) : ‖R i * Y‖ ≤ ‖Y‖ :=
    (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_le_pi_norm ..).trans hR))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (h i (dot R X)).trans ((norm_sum_le ..).trans ?_)
  have hh (j : Fin 3) (_ : j ∈ univ) : ‖R j * X j‖ ≤ ‖X‖ :=
    (h j _).trans (norm_le_pi_norm ..)
  exact (sum_le_sum hh).trans_eq (by simp)

lemma recover_le (hR : ‖R‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (E : Cartesian A) : ‖recover R c z E‖ ≤ 8*‖E‖ := by
  have h (u : ℂ) (hu : ‖u‖ ≤ 1) (Y : Cartesian A) : ‖u • Y‖ ≤ ‖Y‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  have hz' : ‖z^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  refine (norm_add_le ..).trans ((add_le_add
    ((norm_sub_le ..).trans (add_le_add le_rfl ((h _ hz _).trans (turn_le hR _))))
    ((h _ hz' _).trans ((norm_add_le ..).trans (add_le_add
      ((turn_le hR _).trans (mul_le_mul_of_nonneg_left (turn_le hR _) (by norm_num)))
      (h _ hc _))))).trans_eq (by ring))

theorem Normalized.estimate (h : Normalized R c w) (hR : ‖R‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hz : ‖z‖ ≤ 1) (Q D : Cartesian A) :
    ‖scalarFactor c z • D + leading R Q z‖ ≤
      8*‖residue R Q D z‖ + ‖w‖*(7*‖D+(2:ℂ) • Q‖) := by
  rw [h.solve]
  refine (norm_sub_le ..).trans (add_le_add (recover_le hR hc hz _) ?_)
  rw [norm_smul,norm_mul,norm_pow]
  refine mul_le_mul (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hz)) ?_ (norm_nonneg _) (norm_nonneg _)
  exact (norm_add_le ..).trans ((add_le_add (radial_le hR _) ((turn_le hR _).trans
    (mul_le_mul_of_nonneg_left (turn_le hR _) (by norm_num)))).trans_eq (by ring))

lemma leading_add (R X Y : Cartesian A) (z : ℂ) :
    leading R (X+Y) z = leading R X z + leading R Y z := by
  simp only [leading,map_add,smul_add]
  abel

lemma leading_sub (R X Y : Cartesian A) (z : ℂ) :
    leading R (X-Y) z = leading R X z - leading R Y z := by
  simp only [leading,map_sub,smul_sub]
  abel

end Kpz.Yangian.Corrected.Symmetric.Rotation

