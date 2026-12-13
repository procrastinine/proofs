module

public import Mbl.Counting.EnergySchmidtLimit

/-!
# The finite transfer characteristic is a twisted trace

The two-measurement definition uses the final reading minus the
initial one. Consequently the trace with a positive twist angle a
is the characteristic function at −a. Fixed-time convergence of
these finite traces implies precisely the weak convergence used
in the energy Schmidt criterion.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.EnergySchmidt

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Localization.Entanglement
open Mbl.Probability.Packet
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

open MeasureTheory Filter NormedSpace
open scoped Topology

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ}

private lemma exp_scalar (z : ℂ) :
    exp (algebraMap ℂ (Matrix K K ℂ) z) = Complex.exp z • (1 : Matrix K K ℂ) := by
  let : NormedAlgebra ℚ (Matrix K K ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [Complex.exp_eq_exp_ℂ,← map_exp (algebraMap ℂ _) (continuous_algebraMap _ _) z,
    Algebra.algebraMap_eq_smul_one]

lemma propagator_charge (hp : Projective P) (m : I → ℝ) (a : ℝ) :
    propagator (charge P m) a =
      ∑ i, Complex.exp (↑a * ↑(m i) * Complex.I) • P i := by
  let : NormedAlgebra ℚ (Matrix K K ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have he (i : I) : SemiconjBy (P i)
      (algebraMap ℂ (Matrix K K ℂ) (↑a * ↑(m i) * Complex.I))
      (a • (Complex.I • charge P m)) := by
    rw [SemiconjBy,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,
      smul_mul_assoc,smul_mul_assoc,charge_left hp,← Complex.coe_smul,← Complex.coe_smul,
      smul_smul,smul_smul]
    congr 1
    ring
  rw [← mul_one (propagator _ _),← sum_projections hp,Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simpa only [propagator,exp_scalar,mul_smul_comm,mul_one] using (he i).exp_right.eq.symm

omit [Fintype I] in
lemma joint_complex (hp : Projective P) (V : Matrix K K ℂ) (i j : I) :
    (joint P (tracial K) V i j : ℂ) =
      trace (P i * (star V * P j * V)) / (Fintype.card K : ℂ) := by
  let A := star V * P j * V
  have ha : star A = A := by
    simp only [A,star_mul,star_star,(hp.positive j).isHermitian.isSelfAdjoint.star_eq,mul_assoc]
  have ht : star (trace (P i * A)) = trace (P i * A) := by
    rw [← trace_conjTranspose,← star_eq_conjTranspose,star_mul,ha,
      (hp.positive i).isHermitian.isSelfAdjoint.star_eq,trace_mul_comm]
  have he : ((trace (P i * A)).re : ℂ) = trace (P i * A) := by
    apply Complex.ext
    · rfl
    · have h := congrArg Complex.im ht
      rw [Complex.star_def,Complex.conj_im] at h
      rw [Complex.ofReal_im]
      linarith
  rw [joint_trace hp,Complex.ofReal_div,Complex.ofReal_natCast]
  exact congrArg (· / (Fintype.card K : ℂ)) he

/-- Positive twist of the measured observable at time t. -/
def twisted (M H : Matrix K K ℂ) (t a : ℝ) :=
  propagator M a * (propagator H t * propagator M (-a) * propagator H (-t))

private lemma twist_sum (hp : Projective P) (m : I → ℝ) (V : Matrix K K ℂ) (a : ℝ) :
    trace (propagator (charge P m) a * (star V * propagator (charge P m) (-a) * V)) /
      (Fintype.card K : ℂ) =
    ∑ i, ∑ j, (joint P (tracial K) V i j : ℂ) *
      Complex.exp ((↑(-a) : ℂ) * ↑(m j - m i) * Complex.I) := by
  simp only [propagator_charge hp,Matrix.sum_mul,smul_mul_assoc,
    mul_smul_comm,trace_sum,trace_smul,smul_eq_mul,Finset.mul_sum,Finset.sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [joint_complex hp,Complex.ofReal_sub,Complex.ofReal_neg,
    show -(a : ℂ)*(↑(m j)-↑(m i))*Complex.I =
      ↑a*↑(m i)*Complex.I + -↑a*↑(m j)*Complex.I by ring,Complex.exp_add]
  ring

/-- The complex transfer characteristic, including the sign fixed by
the orientation of the two measurements. -/
theorem charFun_twisted (X : QuasimodeBox) (t a : ℝ) :
    charFun (X.law t : Measure ℝ) (-a) =
      trace (twisted (charge X.P X.m) X.H t a) / (Fintype.card X.K : ℂ) := by
  have hs : propagator X.H t = star (propagator X.H (-t)) := by
    rw [star_propagator X.hH.isSelfAdjoint,propagator,neg_smul,smul_neg,neg_neg]
  rw [twisted,hs,twist_sum X.hp,charFun_apply_real]
  unfold QuasimodeBox.law
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_finsetSum_measure]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure,integral_dirac,Complex.real_smul,
      ENNReal.toReal_ofReal (X.weight_nonneg _ _)]
    rfl
  · exact fun _ _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

/-- Testing the finite traces for fixed time and angle supplies the
weak convergence hypothesis in the thermodynamic argument. -/
theorem weak_of_twisted {Y : ℕ → QuasimodeBox}
    {ν : ℝ → Measure ℝ} [∀ t, IsProbabilityMeasure (ν t)]
    (h : ∀ t a, Tendsto (fun n =>
      trace (twisted (charge (Y n).P (Y n).m) (Y n).H t a) /
        (Fintype.card (Y n).K : ℂ)) atTop (𝓝 (charFun (ν t) (-a)))) :
    QuasimodeBox.Weak Y atTop ν := by
  refine QuasimodeBox.weak_of_charFun fun t a => ?_
  have ht := h t (-a)
  simp only [← charFun_twisted,neg_neg] at ht
  exact ht

end Mbl.Counting.EnergySchmidt
