import Kpz.ThermalState.Kubo

/-!
# A finite-interval formula for a Yangian overlap

Let `Q` be the spin to the left of a cut and `Y` the ordered charge on
the whole system. Put `R = i[Q,Y]`. The thermal derivative of the
expectation of `R` can be computed by retaining the energy in any
interior interval. The omitted terms are given explicitly. This version
works before any limits, and the local identity can be summed over bonds.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius Interval
namespace Kpz.ThermalState
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The current leaving the part of the system carrying charge `Q`. -/
def current (H Q : Matrix ι ι ℂ) := -spinDeriv H Q

/-- The thermal derivative of the expectation of the commutator across a cut. -/
def response (H Q Y : Matrix ι ι ℂ) (β : ℝ) :=
  -connected H β H (spinDeriv Q Y)

/-- The ordinary current overlap used in the transport bounds. -/
def overlap (H Q Y : Matrix ι ι ℂ) (β : ℝ) :=
  gibbs H β (current H Q * Y)

variable (H Q Y h A : Matrix ι ι ℂ) (β : ℝ)

theorem spinDeriv_centered :
    spinDeriv Y (centered H β h) = spinDeriv Y h := by
  rw [spinDeriv, centered, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, sub_sub_sub_cancel_right]

theorem gibbs_spinDeriv_zero : gibbs H 0 (spinDeriv Q Y) = 0 := by
  rw [spinDeriv, gibbs_smul, gibbs_sub, gibbs_zero_beta, gibbs_zero_beta,
    trace_mul_comm, sub_self, mul_zero]

theorem hasDerivAt_crossing [Nonempty ι] (hH : Hᴴ = H) :
    HasDerivAt (fun b => gibbs H b (spinDeriv Q Y)) (response H Q Y β) β :=
  hasDerivAt_gibbs H _ β hH

theorem continuous_response [Nonempty ι] (hH : Hᴴ = H) :
    Continuous (response H Q Y) := (continuous_connected H H (spinDeriv Q Y) hH).neg

theorem response_integral [Nonempty ι] (hH : Hᴴ = H) :
    ∫ b in (0:ℝ)..β, response H Q Y b = gibbs H β (spinDeriv Q Y) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun b _ => hasDerivAt_crossing H Q Y b hH)
      ((continuous_response H Q Y hH).intervalIntegrable _ _), gibbs_spinDeriv_zero, sub_zero]

theorem response_integral_unit [Nonempty ι] (hH : Hᴴ = H) :
    (β:ℂ) * (∫ v in (0:ℝ)..1, response H Q Y (v*β)) = gibbs H β (spinDeriv Q Y) := by
  have hd (v : ℝ) :
      HasDerivAt (fun u => gibbs H (u*β) (spinDeriv Q Y))
        ((β:ℂ) * response H Q Y (v*β)) v := by
    refine ((hasDerivAt_crossing H Q Y (v*β) hH).scomp v
      ((hasDerivAt_id' v).mul_const β)).congr_deriv ?_
    rw [one_mul, Complex.real_smul]
  have hc : Continuous (fun v : ℝ => (β:ℂ) * response H Q Y (v*β)) :=
    continuous_const.mul ((continuous_response H Q Y hH).comp (continuous_id.mul continuous_const))
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun b _ => hd b) (hc.intervalIntegrable _ _), one_mul, zero_mul, gibbs_spinDeriv_zero, sub_zero]

/-- Kubo pairing with the current as a commutator across the cut. -/
theorem kubo_current :
    (β:ℂ) * kubo H β Y (current H Q) = gibbs H β (spinDeriv Q Y) := by
  have hk := kubo_commutator H Y Q β
  rw [kubo_by_parts, spinDeriv_swap Y Q, gibbs_neg, neg_neg] at hk
  unfold current kubo
  simp only [strip, Matrix.mul_neg, gibbs_neg, intervalIntegral.integral_neg]
  exact hk

/-- The ordinary overlap at the trace is already the derivative at the origin. -/
theorem overlap_zero : overlap H Q Y 0 = response H Q Y 0 := by
  rw [overlap, response, connected, gibbs_spinDeriv_zero, mul_zero, sub_zero, current,
    Matrix.neg_mul, gibbs_neg]
  rw [spinDeriv, spinDeriv, Matrix.smul_mul, Matrix.mul_smul, gibbs_smul, gibbs_smul,
    Matrix.sub_mul, Matrix.mul_sub, gibbs_sub, gibbs_sub]
  simp only [gibbs_zero_beta, Matrix.mul_assoc]
  rw [trace_mul_cycle' H Y Q]

/-- The Kubo average and the static current overlap differ by an integral
whose first observable is the time derivative of the ordered charge. -/
theorem overlap_integral [Nonempty ι] (hH : Hᴴ = H) :
    overlap H Q Y β = (∫ v in (0:ℝ)..1, response H Q Y (v*β)) -
      Complex.I * (β:ℂ) * stripMoment H β (spinDeriv H Y) (current H Q) := by
  by_cases hb : β = 0
  · simp [hb, overlap_zero]
  have hp := (kubo_current H Q Y β).trans (response_integral_unit H Q Y β hH).symm
  have he := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb) hp
  rw [kubo_to_gibbs] at he
  exact eq_sub_of_add_eq he

/-- The local thermal Ward identity. For the energy `h` on a subinterval,
the second term samples the charge difference across that subinterval. -/
theorem connected_crossing :
    connected H β h (spinDeriv Q Y) =
      (β:ℂ) * kubo H β (spinDeriv H Y) (centered H β h * Q) -
        gibbs H β (spinDeriv h Y * Q) := by
  rw [kubo_commutator, spinDeriv_mul, spinDeriv_centered, spinDeriv_swap Y h,
    spinDeriv_swap Y Q, Matrix.neg_mul, Matrix.mul_neg, gibbs_add, gibbs_neg, gibbs_neg,
    gibbs_centered_mul]
  ring

theorem connected_sub_left (B : Matrix ι ι ℂ) :
    connected H β (A-h) B = connected H β A B - connected H β h B := by
  simp only [connected, gibbs_sub, sub_mul]
  ring

/-- Both error terms are explicit local correlations. If `h` is the
interior energy, the first is a Kubo correlation with the two ends
and the last is the discarded energy outside the interior. -/
theorem response_local :
    response H Q Y β = gibbs H β (spinDeriv h Y * Q)
      - (β:ℂ) * kubo H β (spinDeriv H Y) (centered H β h * Q)
      - connected H β (H-h) (spinDeriv Q Y) := by
  rw [response, connected_sub_left, connected_crossing H Q Y h β]
  ring

theorem response_of_ends {e d : Matrix ι ι ℂ} {σ : ℝ}
    (hE : spinDeriv H Y = (σ:ℂ) • e) (hD : spinDeriv h Y = (σ:ℂ) • d) :
    response H Q Y β = (σ:ℂ) * gibbs H β (d * Q)
      - (β:ℂ) * ((σ:ℂ) * kubo H β e (centered H β h * Q))
      - connected H β (H-h) (spinDeriv Q Y) := by
  rw [response_local H Q Y h β, hE, hD, kubo_smul, Matrix.smul_mul, gibbs_smul]

end Kpz.ThermalState
