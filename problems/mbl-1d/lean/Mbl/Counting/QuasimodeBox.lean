module

public import Mbl.Counting.QuasimodeReverse
public import Mbl.Limits.JointBasis
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# A finite box with a charge measurement

Both the dimension and the measured readings may change with the box.
Conservation of total charge supplies the joint energy and charge
basis needed to pass from the measured law to a basis of quasimodes.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ENNReal

universe u v

/-- A projective reading compatible with a conserved observable Q.
Take Q = 0 when no symmetry restriction is imposed on the basis. -/
structure QuasimodeBox where
  K : Type u
  I : Type v
  [fK : Fintype K]
  [dK : DecidableEq K]
  [nK : Nonempty K]
  [fI : Fintype I]
  P : I → Matrix K K ℂ
  m : I → ℝ
  H : Matrix K K ℂ
  Q : Matrix K K ℂ
  hH : H.IsHermitian
  hQ : Q.IsHermitian
  hc : Commute H Q
  hp : Projective P
  hP : ∀ i, Commute Q (P i)

namespace QuasimodeBox

attribute [instance] fK dK nK fI

variable (X : QuasimodeBox) {η r R T : ℝ}

/-- Best mean probability of a charge interval of width r. -/
def B (η r : ℝ) := bestInterval X.P X.m X.H X.Q η r

/-- Time-averaged probability of a transfer of magnitude at most r. -/
def p (T r : ℝ) := triangular (fun t => inRange X.P X.m X.H t r) T

theorem B_nonneg (η r : ℝ) : 0 ≤ X.B η r := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨U, _, rfl⟩
  refine div_nonneg (sum_nonneg fun i _ => Real.iSup_nonneg fun z => ?_) (by positivity)
  exact sum_nonneg fun _ _ => sectorProb_nonneg X.hp U i _

theorem B_le_one (η r : ℝ) : X.B η r ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨U, hU, rfl⟩
  exact meanInterval_le_one X.hp hU.1 X.m r

theorem forward (hT : 0 < T) (hr : 0 ≤ r) (hη : 0 ≤ η) :
    max (X.B η r - η*T/4) 0 ^ 2 ≤ (if r = 0 then 1 else 2) * X.p T r :=
  quasimode_forward X.hH X.hp X.m X.Q hT hr hη

theorem reverse (hT : 0 < T) (hη : 0 < η) (hr : 0 < r) (hR : 0 ≤ R) :
    max (X.p T R - R/r - 1/(T*η)) 0 ^ 2 ≤ X.B η r := by
  obtain ⟨U, hU, E, c, he, hc⟩ := Mbl.Limits.joint_pair X.hH X.hQ X.hc
  exact quasimode_reverse X.hH X.hp X.m hU he hc X.hP hT hη hr hR

theorem deficit (hT : 0 < T) (hη : 0 < η) (hr : 0 < r) (hR : 0 ≤ R) :
    1 - X.B η r ≤ 2 * (1 - X.p T R + R/r + 1/(T*η)) := by
  obtain ⟨U, hU, E, c, he, hc⟩ := Mbl.Limits.joint_pair X.hH X.hQ X.hc
  exact quasimode_deficit X.hH X.hp X.m hU he hc X.hP hT hη hr hR


def weight (t : ℝ) (a : X.I × X.I) :=
  joint X.P (tracial X.K) (propagator X.H (-t)) a.1 a.2

theorem weight_nonneg (t : ℝ) (a : X.I × X.I) : 0 ≤ X.weight t a :=
  joint_nonneg tracial_pos _ _ _

theorem weight_total (t : ℝ) : ∑ a, X.weight t a = 1 := by
  rw [Fintype.sum_prod_type]
  exact joint_normalized X.hp trace_tracial (propagator_unitary X.hH.isSelfAdjoint _)

/-- The law of net transfer, with all repeated readings summed. -/
def law (t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨∑ a : X.I × X.I, ENNReal.ofReal (X.weight t a) • Measure.dirac (X.m a.2-X.m a.1), by
    constructor
    simp only [_root_.sum_apply, _root_.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => X.weight_nonneg t a), X.weight_total,
      ENNReal.ofReal_one]⟩

theorem integral_law (t : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂(X.law t : Measure ℝ)) =
      ∑ a, X.weight t a * f (X.m a.2-X.m a.1) := by
  unfold law
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl fun a _ => ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (X.weight_nonneg _ _)]
  · exact fun _ _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem continuous_integral (f : ℝ → ℝ) : Continuous (fun t => ∫ x, f x ∂(X.law t : Measure ℝ)) := by
  simp only [integral_law]
  exact continuous_finsetSum _ fun a _ => (joint_continuous _ _ _ _).mul continuous_const

theorem law_inRange (t r : ℝ) :
    (X.law t : Measure ℝ).real {x | |x| ≤ r} = inRange X.P X.m X.H t r := by
  have h := X.integral_law t (({x : ℝ | |x| ≤ r}).indicator (fun _ => 1))
  rw [integral_indicator (measurableSet_le continuous_abs.measurable measurable_const),
    setIntegral_const, smul_eq_mul, mul_one, Fintype.sum_prod_type] at h
  simpa only [Set.indicator, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero, weight,
    inRange] using h

end QuasimodeBox
end Mbl.Counting
