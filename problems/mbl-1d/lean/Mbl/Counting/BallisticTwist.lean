module

public import Mbl.Counting.BallisticMoments
public import Mbl.Counting.EnergySchmidtCharacteristic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Measuring motion of the energy twist

The squared tracial displacement of the finite-volume twist is exactly
twice the real characteristic-function deficit. Integrating two global
cosine bounds gives upper and lower estimates in terms of the second
and fourth moments. There is no restriction on the twist angle.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Ballistic

open Matrix Finset MeasureTheory Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

open EnergySchmidt (twisted charFun_twisted)

private theorem cosine_lower_nonneg {y : ℝ} (hy : 0 ≤ y) :
    y^2 - y^4/12 ≤ 2*(1-Real.cos y) := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hy
    ((show Continuous (fun x : ℝ => x-x^3/6) by fun_prop).intervalIntegrable _ _)
    (Real.continuous_sin.intervalIntegrable _ _) (fun x hx => Real.sin_ge_sub_cube hx.1)
  rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x^3/6) by fun_prop).intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_div,integral_pow,integral_sin,Real.cos_zero] at h
  norm_num at h
  linarith

theorem cosine_lower (y : ℝ) : y^2 - y^4/12 ≤ 2*(1-Real.cos y) := by
  have h := cosine_lower_nonneg (abs_nonneg y)
  rwa [sq_abs,show |y|^4 = y^4 by
      rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,pow_mul,sq_abs],Real.cos_abs] at h

theorem cosine_upper (y : ℝ) : 2*(1-Real.cos y) ≤ y^2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := y)]

variable (X : QuasimodeBox)

/-- The squared Hilbert–Schmidt displacement in normalized trace. -/
def motion (t a : ℝ) := hsSq (twisted (charge X.P X.m) X.H t a - 1)

theorem twisted_unitary (t a : ℝ) :
    twisted (charge X.P X.m) X.H t a ∈ unitary (Matrix X.K X.K ℂ) := by
  have h (s : ℝ) := propagator_unitary (charge_hermitian X.hp X.m).isSelfAdjoint s
  have h' (s : ℝ) := propagator_unitary X.hH.isSelfAdjoint s
  exact mul_mem (h a) (mul_mem (mul_mem (h' t) (h (-a))) (h' (-t)))

theorem motion_eq (t a : ℝ) :
    motion X t a = 2*(1 - (charFun (X.law t : Measure ℝ) (-a)).re) := by
  let Z := twisted (charge X.P X.m) X.H t a
  have hu : hsSq Z = 1 := by
    rw [hsSq,(Unitary.mem_iff.mp (twisted_unitary X t a)).1,trace_one,
      Complex.natCast_re,div_self (by positivity)]
  have ht := hsSq_sub_smul Z 1 1
  rw [hu,one_smul,tracePair_comm,tracePair,star_one,one_mul,
    hsSq_sign isHermitian_one (one_mul _)] at ht
  rw [motion,charFun_twisted,Complex.div_natCast_re]
  change hsSq (Z-1) = 2*(1-(trace Z).re/(Fintype.card X.K : ℝ))
  linarith

theorem motion_sum (t a : ℝ) :
    motion X t a = ∑ i, X.weight t i * (2*(1-Real.cos (a*(X.m i.2-X.m i.1)))) := by
  rw [motion_eq,Escape.re_charFun,X.integral_law]
  simp only [neg_mul,Real.cos_neg]
  calc
    _ = 2*((∑ i, X.weight t i) -
        ∑ i, X.weight t i * Real.cos (a*(X.m i.2-X.m i.1))) := by rw [X.weight_total]
    _ = _ := by
      rw [← sum_sub_distrib,Finset.mul_sum]
      exact sum_congr rfl fun i _ => by ring

/-- A lower bound at any angle with a fourth moment correction. -/
theorem motion_lower (t a : ℝ) :
    a^2*transferMoment X t 2 - a^4*transferMoment X t 4 / 12 ≤ motion X t a := by
  rw [motion_sum,transfer_sum,transfer_sum,Finset.mul_sum,Finset.mul_sum,
    Finset.sum_div,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (cosine_lower _)
    (X.weight_nonneg _ _))
  ring

theorem motion_upper (t a : ℝ) : motion X t a ≤ a^2*transferMoment X t 2 := by
  rw [motion_sum,transfer_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (cosine_upper _) (X.weight_nonneg _ _)).trans_eq ?_
  ring

/-- An upper bound using only a single marginal. -/
theorem upper (t a u : ℝ) :
    motion X t a ≤ 4*a^2 * hsSq (centered X u) := by
  refine (motion_upper X t a).trans
    ((mul_le_mul_of_nonneg_left (second_upper X t u) (sq_nonneg _)).trans_eq ?_)
  ring

end Mbl.Counting.Ballistic
