import Kpz.ThermalState.Gibbs

/-!
# Kubo's identity on a finite interval

Moving the ordered charge through imaginary time replaces a current
pairing by a commutator across the cut. The error in replacing a Kubo
pairing by a static product is a weighted integral of a derivative.
For a conserved ordered charge this error only involves boundary spins.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius Interval
namespace Kpz.ThermalState
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conjugation by `exp(tH)`. -/
def imaginary (H : Matrix ι ι ℂ) (t : ℝ) (A : Matrix ι ι ℂ) :=
  weight H (-t) * A * weight H t

/-- The ordered thermal correlation at a fraction `u` of the imaginary-time interval. -/
def strip (H : Matrix ι ι ℂ) (β : ℝ) (A B : Matrix ι ι ℂ) (u : ℝ) : ℂ :=
  gibbs H β (imaginary H (u*β) A * B)

/-- The canonical pairing, with the first operator already adjointed when required. -/
def kubo (H : Matrix ι ι ℂ) (β : ℝ) (A B : Matrix ι ι ℂ) : ℂ :=
  ∫ u in (0:ℝ)..1, strip H β A B u

/-- The boundary term produced when the first operator is moved across imaginary time. -/
def stripMoment (H : Matrix ι ι ℂ) (β : ℝ) (A B : Matrix ι ι ℂ) : ℂ :=
  ∫ u in (0:ℝ)..1, (u:ℂ) * strip H β A B u

variable (H A B : Matrix ι ι ℂ) (β t u : ℝ)

@[simp] theorem imaginary_zero : imaginary H 0 A = A := by simp [imaginary]

theorem imaginary_smul (z : ℂ) : imaginary H t (z • A) = z • imaginary H t A := by
  rw [imaginary, imaginary, Matrix.mul_smul, Matrix.smul_mul]

theorem imaginary_of_commute (hA : Commute H A) : imaginary H t A = A := by
  rw [imaginary, (commute_weight H _ hA).eq, Matrix.mul_assoc, weight_neg_mul, Matrix.mul_one]

theorem imaginary_spinDeriv :
    imaginary H t (spinDeriv H A) = spinDeriv H (imaginary H t A) := by
  have h₁ := (commute_weight H (-t) (Commute.refl _)).eq
  have h₂ := (commute_weight H t (Commute.refl _)).eq
  simp only [spinDeriv, imaginary, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul]
  rw [← Matrix.mul_assoc _ H A, h₁]
  simp only [Matrix.mul_assoc, h₂]

theorem hasDerivAt_weight_neg :
    HasDerivAt (fun v : ℝ => weight H (-v)) (weight H (-t) * H) t := by
  refine ((hasDerivAt_weight H (-t)).scomp t (hasDerivAt_neg' t)).congr_deriv ?_
  rw [neg_one_smul, Matrix.mul_neg, neg_neg]

theorem hasDerivAt_imaginary :
    HasDerivAt (fun v => imaginary H v A) (imaginary H t (H*A-A*H)) t := by
  have h := hasDerivAt_exp_smul_const' (-H) t
  refine (((hasDerivAt_weight_neg H t).mul_const A).mul h).congr_deriv ?_
  simp only [imaginary, weight, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg]
  rfl

@[simp] theorem strip_zero : strip H β A B 0 = gibbs H β (A*B) := by simp [strip]

@[simp] theorem strip_one : strip H β A B 1 = gibbs H β (B*A) := by
  rw [strip, one_mul, imaginary, gibbs, gibbs]
  simp only [← Matrix.mul_assoc, weight_mul_neg, Matrix.one_mul]
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem strip_smul (z : ℂ) : strip H β (z • A) B u = z * strip H β A B u := by
  rw [strip, imaginary_smul, Matrix.smul_mul, gibbs_smul, strip]

theorem strip_smul_right (z : ℂ) : strip H β A (z • B) u = z * strip H β A B u := by
  rw [strip, Matrix.mul_smul, gibbs_smul, strip]

theorem hasDerivAt_strip :
    HasDerivAt (strip H β A B) ((β:ℂ) * strip H β (H*A-A*H) B u) u := by
  have h := hasDerivAt_gibbs_obs H β ((hasDerivAt_imaginary H A (u*β)).mul_const B)
  refine (h.scomp u ((hasDerivAt_id' u).mul_const β)).congr_deriv ?_
  rw [one_mul, Complex.real_smul]
  rfl

theorem continuous_strip : Continuous (strip H β A B) :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_strip H A B β v).continuousAt

theorem continuous_weighted_strip :
    Continuous (fun u : ℝ => (u:ℂ) * strip H β A B u) :=
  Complex.continuous_ofReal.mul (continuous_strip H A B β)

theorem strip_by_parts :
    strip H β (spinDeriv H A) B u = -strip H β A (spinDeriv H B) u := by
  rw [strip, imaginary_spinDeriv, gibbs_integration_by_parts, strip]

theorem kubo_smul (z : ℂ) : kubo H β (z • A) B = z * kubo H β A B := by
  unfold kubo
  simp only [strip_smul, intervalIntegral.integral_const_mul]

theorem kubo_by_parts :
    kubo H β (spinDeriv H A) B = -kubo H β A (spinDeriv H B) := by
  unfold kubo
  simp only [strip_by_parts, intervalIntegral.integral_neg]

theorem stripMoment_smul (z : ℂ) :
    stripMoment H β (z • A) B = z * stripMoment H β A B := by
  unfold stripMoment
  simp_rw [strip_smul, mul_left_comm _ z]
  rw [intervalIntegral.integral_const_mul]

theorem kubo_of_commute (hA : Commute H A) :
    kubo H β A B = gibbs H β (A*B) := by
  simp [kubo, strip, imaginary_of_commute H A _ hA]

/-- The canonical commutator identity, including zero inverse temperature. -/
theorem kubo_commutator :
    (β:ℂ) * kubo H β (spinDeriv H A) B = -gibbs H β (spinDeriv A B) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun v _ => hasDerivAt_strip H A B β v)
    ((continuous_const.mul (continuous_strip H (H*A-A*H) B β)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, strip_one, strip_zero] at he
  change (β:ℂ) * kubo H β (H*A-A*H) B = _ at he
  rw [spinDeriv, kubo_smul, mul_left_comm, he, spinDeriv, gibbs_smul, gibbs_sub]
  ring



theorem hasDerivAt_weighted_strip :
    HasDerivAt (fun v : ℝ => (v:ℂ) * strip H β A B v)
      (strip H β A B u + (β:ℂ) * ((u:ℂ) * strip H β (H*A-A*H) B u)) u := by
  refine ((Complex.ofRealCLM.hasDerivAt).mul (hasDerivAt_strip H A B β u)).congr_deriv ?_
  change (↑(1:ℝ) : ℂ) * _ + (u:ℂ) * _ = _
  rw [Complex.ofReal_one, one_mul, mul_left_comm (u:ℂ)]

/-- Moving imaginary time past the first observable costs exactly a time
moment of its commutator. The order on the right is the ordinary product. -/
theorem kubo_to_gibbs :
    kubo H β A B = gibbs H β (B*A) +
      Complex.I * (β:ℂ) * stripMoment H β (spinDeriv H A) B := by
  have h₁ := (continuous_strip H A B β).intervalIntegrable (μ := volume) 0 1
  have h₂ : IntervalIntegrable
      (fun v : ℝ => (β:ℂ) * ((v:ℂ) * strip H β (H*A-A*H) B v)) volume 0 1 :=
    (continuous_const (y := (β:ℂ)) |>.mul
    (continuous_weighted_strip H (H*A-A*H) B β)).intervalIntegrable (μ := volume) 0 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun v _ => hasDerivAt_weighted_strip H A B β v)
    (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    strip_one, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, sub_zero] at he
  change kubo H β A B + (β:ℂ) * stripMoment H β (H*A-A*H) B = _ at he
  rw [spinDeriv, stripMoment_smul, ← he]
  linear_combination - (β:ℂ) * stripMoment H β (H*A-A*H) B * Complex.I_sq

end Kpz.ThermalState
