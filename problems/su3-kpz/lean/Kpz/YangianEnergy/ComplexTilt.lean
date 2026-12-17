import Kpz.YangianEnergy.AnalyticRatio
import Kpz.YangianEnergy.FieldLimit
import Kpz.ThermalTransport.Static

/-!
# Entire numerators for a conserved perturbation of a Gibbs state

The complex parameter multiplies a Hermitian charge commuting with
the original Hamiltonian. The reference Gibbs state is fixed, so
operator norm estimates give bounds independent of matrix dimension.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


namespace Thermodynamic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H W A : Mat ι)

def denominator (z : ℂ) := gibbs H 1 (NormedSpace.exp (z • (-W)))

def numerator (z : ℂ) :=
  gibbs H 1 (NormedSpace.exp (z • (-W)) * ((2:ℂ)⁻¹ • (A+Aᴴ)))

private def functional : Mat ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := gibbs H 1
    map_add' := fun X Y => gibbs_add H X Y 1
    map_smul' := fun z X => gibbs_smul H X 1 z }

lemma denominator_entire : Differentiable ℂ (denominator H W) :=
  (functional H).differentiable.comp
    (show Differentiable ℂ (fun z : ℂ => NormedSpace.exp (z • (-W))) from
      fun z => (hasDerivAt_exp_smul_const (-W) z).differentiableAt)

lemma numerator_entire : Differentiable ℂ (numerator H W A) :=
  (functional H).differentiable.comp
    ((show Differentiable ℂ (fun z : ℂ => NormedSpace.exp (z • (-W))) from
      fun z => (hasDerivAt_exp_smul_const (-W) z).differentiableAt).mul_const _)

variable [Nonempty ι] {H W : Mat ι} (hh : Hᴴ = H) (hw : Wᴴ = W) (hc : Commute H W)

include hh in
lemma norm_denominator (W : Mat ι) (z : ℂ) :
    ‖denominator H W z‖ ≤ Real.exp (‖z‖ * ‖W‖) := by
  refine (norm_gibbs_le _ _ _ hh).trans ((Kpz.Experiment.norm_exp_le _).trans ?_)
  rw [norm_smul,norm_neg]

include hh in
lemma norm_numerator (W A : Mat ι) (z : ℂ) :
    ‖numerator H W A z‖ ≤ Real.exp (‖z‖ * ‖W‖) * ‖A‖ := by
  refine (norm_gibbs_le _ _ _ hh).trans ((norm_mul_le ..).trans
    (mul_le_mul ((Kpz.Experiment.norm_exp_le _).trans ?_) ?_ (norm_nonneg _) (by positivity)))
  · rw [norm_smul,norm_neg]
  rw [norm_smul,norm_inv,Complex.norm_ofNat]
  have ht := norm_add_le A Aᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at ht
  linarith

include hc in
omit [Nonempty ι] in
lemma denominator_eq (s : ℝ) :
    denominator H W s = partition (tilt H 1 W s) 1 / partition H 1 := by
  rw [denominator, Complex.coe_smul, gibbs, partition, partition, tilt_weight hc]
  rfl

include hh in
lemma denominator_zero (W : Mat ι) : denominator H W 0 = 1 := by
  rw [denominator, zero_smul, NormedSpace.exp_zero, gibbs_one H 1 hh]

include hh hw hc

lemma denominator_real (s : ℝ) :
    denominator H W s = ((denominator H W s).re:ℂ) ∧ 0 < (denominator H W s).re := by
  have ht := tilt_herm hh hw 1 s
  have re (X : Mat ι) (hX : Xᴴ = X) : partition X 1 = ((partition X 1).re:ℂ) :=
    Complex.ext rfl (by simp [partition_im _ _ hX])
  rw [denominator_eq hc, re _ hh, re _ ht, ← Complex.ofReal_div, Complex.ofReal_re]
  exact ⟨rfl,div_pos (partition_pos _ _ ht) (partition_pos _ _ hh)⟩

lemma numerator_eq (A : Mat ι) (s : ℝ) :
    numerator H W A s = ((gibbs (tilt H 1 W s) 1 A).re:ℂ) * denominator H W s := by
  let Y := (2:ℂ)⁻¹ • (A+Aᴴ)
  have ht := tilt_herm hh hw 1 s
  have hy : gibbs (tilt H 1 W s) 1 Y = ((gibbs (tilt H 1 W s) 1 A).re:ℂ) := by
    rw [show Y = _ from rfl, gibbs_smul, gibbs_add,
      ← Kpz.ThermalTransport.gibbs_star _ _ 1 ht, Complex.add_conj]
    push_cast
    ring
  rw [← hy, denominator_eq hc, numerator, Complex.coe_smul, gibbs, gibbs,
    ← Matrix.mul_assoc, tilt_weight hc 1 s]
  have hz := partition_ne_zero _ 1 ht
  rw [← mul_div_assoc, div_mul_cancel₀ _ hz]
  rfl

lemma log_denominator_derivative (s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (denominator H W t).re)
      (-(gibbs (tilt H 1 W s) 1 W).re) s := by
  have he (t : ℝ) : Real.log (denominator H W t).re =
      Real.log (partition (tilt H 1 W t) 1).re - Real.log (partition H 1).re := by
    have ht := tilt_herm hh hw 1 t
    have h : partition H 1 = ((partition H 1).re:ℂ) :=
      Complex.ext rfl (by simp [partition_im _ _ hh])
    rw [denominator_eq hc, h, Complex.div_ofReal_re, Complex.ofReal_re,
      Real.log_div (partition_pos _ _ ht).ne' (partition_pos _ _ hh).ne']
  simp_rw [he]
  exact (tilt_log_deriv 1 hh hw hc s).sub_const _

end Thermodynamic
end Kpz.Yangian
