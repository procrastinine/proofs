import Kpz.ThermalState.Transfer

/-!
# Uniform order bounds on the transfer operator

A correction at a cut and its inverse have bounded operator norm. This
gives a uniform bound on the inverse partition ratio. If the correction
is truncated before it reaches the first observable, the transferred
observable also has an explicit positive lower bound.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

/-- A uniform bound on a correction and its inverse, stated in the
form used by the order comparisons. -/
structure Controlled (M : ℝ) (E : Obs d n) : Prop where
  norm : ‖E‖ ≤ M
  lower : (M^2)⁻¹ • (1 : Obs d n) ≤ Eᴴ * E

variable {M β : ℝ} {E F A H L R : Obs d n} {p : ℕ}

omit [NeZero d] in
theorem Controlled.of_inverse (hm : 0 < M) (hf : F * E = 1) (he : ‖E‖ ≤ M) (hf' : ‖F‖ ≤ M) :
    Controlled M E := ⟨he, lower_sq hf hm hf'⟩

theorem Controlled.sandwich {a : ℕ} (he : Controlled M E) (hs : After a E)
    (ha : Before a A) (hp : 0 ≤ A) :
    (M^2)⁻¹ • A ≤ Eᴴ * A * E ∧ Eᴴ * A * E ≤ M^2 • A := by
  have hc := ((commute_separate ha hs.adjoint).symm.mul_left (commute_separate ha hs).symm)
  have hcomm (c : ℝ) : Commute (c • (1 : Obs d n)) A := (Commute.one_left _).smul_left _
  have hlo := (hc.sub_left (hcomm (M^2)⁻¹)).mul_nonneg (sub_nonneg.mpr he.lower) hp
  have hhi := ((hcomm (M^2)).sub_left hc).mul_nonneg (sub_nonneg.mpr (upper_sq he.norm)) hp
  rw [Matrix.mul_assoc, (commute_separate ha hs).eq, ← Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_nonneg] at hlo hhi
  exact ⟨hlo,hhi⟩

namespace ThermalCut

variable (U : ThermalCut p H L R β E)
include U

theorem positive (F : Obs d n) (ha : 0 ≤ A) : 0 ≤ transfer p H L R β F A :=
  smul_nonneg (inv_nonneg.mpr U.ratio_pos.le)
    (prefixState_positive β U.left U.before (sandwich_nonneg ha _))

theorem bound_ratio (hE : Controlled M E) : (M^2)⁻¹ ≤ cutRatio H L R β := by
  have h := U.expectation_transfer 1
  rw [transfer, gibbs_real_smul, gibbs_one _ _ U.full, Matrix.mul_one, Complex.ofReal_inv] at h
  have heq := congrArg (fun z => (cutRatio H L R β : ℂ) * z) h
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr U.ratio_pos.ne'), one_mul] at heq
  have hw := gibbs_mono U.right β (prefixState_mono β U.left U.before hE.lower)
  rw [prefixState_scalar β U.left U.before, gibbs_real_one U.right, heq, mul_one,
    Complex.real_le_real] at hw
  exact hw

theorem inv_ratio_le (hm : 0 < M) (hE : Controlled M E) :
    (cutRatio H L R β)⁻¹ ≤ M^2 :=
  (inv_le_comm₀ U.ratio_pos (sq_pos_of_pos hm)).mpr (U.bound_ratio hE)

theorem order_interval {a : ℕ} (hf : Controlled M F) (hs : After a F)
    (ha : Before a A) (hp : 0 ≤ A) (hap : a ≤ p) :
    ∃ m : ℝ,
      ((M^2)⁻¹*m) • (1 : Obs d n) ≤ transfer p H L R β F A ∧
      transfer p H L R β F A ≤ (M^2*m) • (1 : Obs d n) := by
  let z := (cutRatio H L R β)⁻¹
  let m := z * (gibbs L β A).re
  have eq (c : ℝ) : z • prefixState p L β (c • A) = (c*m) • (1 : Obs d n) := by
    rw [prefixState_smul, prefixState_before β U.left U.before (ha.weaken hap),
      ← ofReal_re_of_nonneg (gibbs_nonnegative U.left β hp), Complex.coe_smul, smul_smul,
      smul_smul]
    unfold m
    rw [mul_left_comm, mul_assoc]
  refine ⟨m, ?_, ?_⟩
  · rw [← eq]
    exact smul_le_smul_of_nonneg_left
      (prefixState_mono β U.left U.before (hf.sandwich hs ha hp).1) (inv_nonneg.mpr U.ratio_pos.le)
  · rw [← eq]
    exact smul_le_smul_of_nonneg_left
      (prefixState_mono β U.left U.before (hf.sandwich hs ha hp).2) (inv_nonneg.mpr U.ratio_pos.le)

theorem order_expectation {a : ℕ} (hm : 0 < M) (hf : Controlled M F) (hs : After a F)
    (ha : Before a A) (hp : 0 ≤ A) (hap : a ≤ p) :
    let X := transfer p H L R β F A
    let t := (gibbs R β X).re
    ((M^4)⁻¹*t) • (1 : Obs d n) ≤ X ∧ X ≤ (M^4*t) • (1 : Obs d n) := by
  obtain ⟨m,hl,hu⟩ := U.order_interval hf hs ha hp hap
  have hl' := (Complex.le_def.mp (gibbs_mono U.right β hl)).1
  have hu' := (Complex.le_def.mp (gibbs_mono U.right β hu)).1
  rw [gibbs_real_one U.right, Complex.ofReal_re] at hl' hu'
  constructor
  · refine le_trans ?_ hl
    refine smul_le_smul_of_nonneg_right ?_ zero_le_one
    refine le_trans (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ (M^4)⁻¹)) ?_
    exact le_of_eq (by field_simp)
  · refine le_trans hu ?_
    refine smul_le_smul_of_nonneg_right ?_ zero_le_one
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ M^4))
    exact le_of_eq (by field_simp)

end ThermalCut
end Kpz.ThermalState
