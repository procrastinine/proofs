module

public import Mbl.Limits.CyclicBound
public import Mbl.Limits.BandKernel

/-!
# A frequency estimate at a single time step

Testing the scalar cutoff on a trigonometric polynomial bounds its
integral by a weighted sum of the squared approximation error and
the squared change over one time step. The weights admit optimization
after passing to the derivative.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
open BoundedContinuousFunction

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {x y : E} {ν : ProbabilityMeasure ℝ} {t w c : ℝ}

lemma integrable_norm_sq (ν : ProbabilityMeasure ℝ) (f : ℝ →ᵇ ℂ) :
    Integrable (fun ω => ‖f ω‖^2) (ν : Measure ℝ) := by
  simpa only [norm_mul, Complex.norm_conj, ← sq] using (product_integrable ν f f).norm

theorem HasLaw.penalty_poly (h : D.HasLaw x ν) (ht : 0 < t) (hw : 0 < w) (hc : 0 < c)
    (hy : y ∈ D.cyclic x) :
    (∫ ω, Band.kernel t w ω ∂(ν : Measure ℝ)) ≤
      D.penalty x t (1+c) ((1+c⁻¹)/(t*w)^2) y := by
  obtain ⟨f, hf⟩ := polynomial_of_mem hy
  let g : ℝ →ᵇ ℂ := 1 - f
  let p := innerProbChar t * f - f
  have hg : (x-y,g) ∈ D.polynomials x := (D.polynomials x).sub_mem
    (D.zero_mem_polynomials x) hf
  have hp : (D.U t y - y,p) ∈ D.polynomials x := (D.polynomials x).sub_mem
    (polynomial_translate hf t) hf
  let A := 1+c
  let B := (1+c⁻¹)/(t*w)^2
  have hi := (integrable_norm_sq ν g).const_mul A
  have hj := (integrable_norm_sq ν p).const_mul B
  calc
    _ ≤ ∫ ω, (A * ‖g ω‖^2 + B * ‖p ω‖^2) ∂(ν : Measure ℝ) := by
      apply integral_mono (Band.kernel_integrable _ _ _) (hi.add hj)
      intro ω
      apply le_trans (Band.kernel_le ht hw hc ω (f ω))
      change _ ≤ (1+c) * ‖1-f ω‖^2 + (1+c⁻¹)/(t*w)^2 * ‖innerProbChar t ω * f ω - f ω‖^2
      rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
    _ = _ := by
      rw [integral_add hi hj, integral_const_mul, integral_const_mul,
        h.polynomial_norm hg, h.polynomial_norm hp]
      rfl

variable [CompleteSpace E]

/-- The discrete one-orbit estimate applies to every vector in the space. -/
theorem HasLaw.penalty_step (h : D.HasLaw x ν) (ht : 0 < t) (hw : 0 < w) (hc : 0 < c)
    (q : E) :
    (∫ ω, Band.kernel t w ω ∂(ν : Measure ℝ)) ≤
      D.penalty x t (1+c) ((1+c⁻¹)/(t*w)^2) q :=
  penalty_extension (by positivity) (by positivity) (fun _ => h.penalty_poly ht hw hc) q

end Dynamics

end Mbl.Limits
