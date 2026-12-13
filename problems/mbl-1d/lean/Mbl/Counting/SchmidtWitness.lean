module

public import Mbl.Counting.SchmidtFilter
public import Mbl.Counting.ScaleDecayFilter

/-!
# Controlling the largest Schmidt weight by a positive angular average

The resolvent of the detached energy is controlled by the Fourier
amplitude of the energy distribution on the left. The angular average
can be taken against the same Laplace law at every cut.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.SchmidtFilter

open Matrix Finset MeasureTheory ScaleDecay
open scoped Matrix.Norms.L2Operator

variable {L R : Type*} [Fintype L] [Fintype R]

/-- The characteristic function of the left energy in a pure state
given by its coefficient matrix. -/
def amplitude (u : L → ℝ) (X : Matrix L R ℂ) (a : ℝ) :=
  ∑ i, (rowWeight X i : ℂ) * Complex.exp (((u i*a : ℝ) : ℂ) * Complex.I)

private theorem resolvent_on_point (s : ℝ) :
    (∫ a, (charFun (Measure.dirac s) a).re ∂angle) = 1/(1+s^2) := by
  rw [← test, resolvent, integral_dirac]

private theorem kernel_integral (u : L → ℝ) (X : Matrix L R ℂ) (z : ℝ) :
    kernel u X z =
       ∫ a, ∑ i, rowWeight X i * (charFun (Measure.dirac (u i + z)) a).re ∂angle := by
  rw [integral_finsetSum _ (fun i _ => (re_integrable _).const_mul _)]
  simp only [kernel,integral_const_mul,resolvent_on_point]

private theorem phase_bound_sum (u : L → ℝ) (X : Matrix L R ℂ) (a z : ℝ) :
    ∑ i, rowWeight X i * (charFun (Measure.dirac (u i+z)) a).re ≤
        ‖amplitude u X a‖ := by
  have he : ∑ i, rowWeight X i * (charFun (Measure.dirac (u i+z)) a).re =
      (amplitude u X a * Complex.exp (((z*a:ℝ) : ℂ)*Complex.I)).re := by
    rw [amplitude,Finset.sum_mul, Complex.re_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [charFun_dirac, RCLike.inner_apply, conj_trivial]
    rw [mul_assoc,← Complex.exp_add,Complex.re_ofReal_mul]
    congr 3
    push_cast
    ring
  rw [he]
  exact (Complex.re_le_norm _).trans_eq (by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])

private lemma integrable_sqrt {D : ℝ → ℝ} (hi : Integrable D angle)
    (hd : ∀ a, 0 ≤ D a) : Integrable (fun a => Real.sqrt (D a)) angle := by
  refine (hi.add (integrable_const 1)).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
  filter_upwards with a
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change _ ≤ D a + 1
  nlinarith [Real.sq_sqrt (hd a),sq_nonneg (Real.sqrt (D a)-1)]

/-- Cauchy--Schwarz for the square root of a bounded observation. -/
theorem avg_sqrt {D : ℝ → ℝ} (hi : Integrable D angle) (hd : ∀ a, 0 ≤ D a) :
    (∫ a, Real.sqrt (D a) ∂angle) ≤ Real.sqrt (∫ a, D a ∂angle) := by
  have hs := integrable_sqrt hi hd
  let m := ∫ a, Real.sqrt (D a) ∂angle
  have hx : (∫ a, 2*m * Real.sqrt (D a) ∂angle) ≤
      ∫ a, D a + m^2 ∂angle := by
    refine integral_mono (hs.const_mul _) (hi.add (integrable_const _)) (fun a => ?_)
    nlinarith [Real.sq_sqrt (hd a),sq_nonneg (Real.sqrt (D a) - m)]
  rw [integral_const_mul, integral_add hi (integrable_const _),
    integral_const,probReal_univ,one_smul] at hx
  apply Real.le_sqrt_of_sq_le
  change 2*m*m ≤ _ + m^2 at hx
  change m^2 ≤ _
  linarith

theorem kernel_le (u : L → ℝ) (X : Matrix L R ℂ)
    {D : ℝ → ℝ} {δ : ℝ} (hi : Integrable D angle) (hd : ∀ a, 0 ≤ D a)
    (hw : ∀ a, ‖amplitude u X a‖ ≤ Real.sqrt (D a) + δ) (z : ℝ) :
    kernel u X z ≤ Real.sqrt (∫ a, D a ∂angle) + δ := by
  have hs := integrable_sqrt hi hd
  rw [kernel_integral]
  have h := integral_mono (μ := angle)
    (integrable_finsetSum univ (fun i _ => (re_integrable (Measure.dirac (u i+z))).const_mul
      (rowWeight X i))) (hs.add (integrable_const δ))
      (fun a => (phase_bound_sum u X a z).trans (hw a))
  change _ ≤ ∫ a, Real.sqrt (D a) + δ ∂angle at h
  rw [integral_add hs (integrable_const _), integral_const,probReal_univ, one_smul] at h
  exact h.trans (add_le_add_left (avg_sqrt hi hd) _)

private theorem scaled {r t : ℝ} (hr : 1 ≤ r) :
    1 / (1+(t/r)^2) ≤ r^2 * (1/(1+t^2)) := by
  have hr' : 0 < r := by linarith
  field_simp
  nlinarith

theorem kernel_scaled {r : ℝ} (hr : 1 ≤ r) (u : L → ℝ) (X : Matrix L R ℂ) (z : ℝ) :
    kernel (fun i => u i / r) X z ≤ r^2 * kernel u X (z*r) := by
  have hr' : 0 < r := by linarith
  unfold kernel
  rw [mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  rw [← show (u i + z*r)/r = u i/r + z by
        rw [add_div,mul_div_cancel_right₀ z hr'.ne']]
  rw [mul_left_comm (r^2)]
  exact mul_le_mul_of_nonneg_left (scaled hr) (by unfold rowWeight; positivity)

variable [DecidableEq L] [DecidableEq R]

/-- A fixed filter width greater than twice the boundary cost suffices.
The residual is scaled by the same width on the two half energies. -/
theorem witness (u : L → ℝ) (v : R → ℝ) (X : Matrix L R ℂ)
    {r δ ε : ℝ} {D : ℝ → ℝ} (hr : 1 ≤ r) (hδ : 0 ≤ δ)
    (hi : Integrable D angle) (hd : ∀ a, 0 ≤ D a)
    (hw : ∀ a, ‖amplitude u X a‖ ≤ Real.sqrt (D a) + δ)
    (hx : ‖residual (fun i => u i / r) (fun j => v j / r) X‖ ≤ ‖X‖/2 + ε) :
    ‖X‖^2 ≤ 8*(r^2 * (Real.sqrt (∫ a, D a ∂angle) + δ)) + 8*ε^2 :=
  weighted _ _ _ (by positivity) (fun z => (kernel_scaled hr u X z).trans
    (mul_le_mul_of_nonneg_left (kernel_le u X hi hd hw _) (sq_nonneg _))) hx

end Mbl.Counting.SchmidtFilter

