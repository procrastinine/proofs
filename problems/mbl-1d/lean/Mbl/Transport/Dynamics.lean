module

public import Mbl.Transport.Differences
public import Mbl.Limits.CyclicPolynomials

/-!
# The current of a differentiable density orbit

For a strongly continuous unitary group, a density vector with
a finite correlation measure has a current if its orbit is
differentiable at zero. Fatou's lemma applied to the difference
quotients proves finiteness of the second moment. Their correlations
then identify the entire current spectrum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

namespace Mbl.Transport

open Mbl.LateTime Mbl.Limits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {x j : E} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {η C δ W : ℝ}

theorem flow_eq (h : ∀ t : ℝ, ⟪x, D.U t x⟫_ℂ = charFun μ t) (t : ℝ) :
    flow μ t = ‖D.U t x - x‖^2 := by
  have hz := h 0
  rw [D.zero, charFun_zero, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow] at hz
  have he := Complex.ofReal_injective hz
  have hi : Integrable (fun ω => (phase ω t).re) μ := (phase_integrable μ t).re
  simp only [flow, displacement_eq]
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, LinearIsometryEquiv.norm_map,
    h t, charFun_real, he, integral_sub (integrable_const _) (hi.const_mul 2), integral_const_mul,
    integral_const, smul_eq_mul]
  ring

def quotient (D : Dynamics E) (x : E) (s : ℝ) := s⁻¹ • (D.U s x - x)

lemma quotient_limit (hj : HasDerivAt (fun t => D.U t x) j 0) :
    Tendsto (quotient D x) (𝓝[≠] 0) (𝓝 j) := by
  unfold quotient
  simpa only [zero_add,D.zero] using hj.tendsto_slope_zero

theorem quotient_norm (h : ∀ t : ℝ, ⟪x, D.U t x⟫_ℂ = charFun μ t) (s : ℝ) :
    (∫ ω, quotientWeight s ω ∂μ) = ‖quotient D x s‖^2 := by
  rw [quotient, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← flow_eq h s]
  exact integral_const_mul _ _

theorem quotient_correlation (h : ∀ t : ℝ, ⟪x, D.U t x⟫_ℂ = charFun μ t) (s t : ℝ) :
    ⟪quotient D x s, D.U t (quotient D x s)⟫_ℂ =
      ∫ ω, quotientWeight s ω • phase ω t ∂μ := by
  rw [quotientWeight_charFun, quotient, ← Complex.coe_smul, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, map_sub, ← D.add, inner_sub_left,
    inner_sub_right, inner_sub_right, D.orbit_inner, D.orbit_inner, add_sub_cancel_right,
    h t, h (t-s), h (t+s), Complex.real_smul, Complex.ofReal_pow]
  ring

theorem second_moment (h : ∀ t : ℝ, ⟪x, D.U t x⟫_ℂ = charFun μ t)
    (hj : HasDerivAt (fun t => D.U t x) j 0) :
    Integrable (fun ω => ω^2) μ := by
  obtain ⟨s,hs⟩ := exists_seq_tendsto (𝓝[≠] (0:ℝ))
  apply integrable_of_tendsto (G := fun n => quotientWeight (s n))
    (Eventually.of_forall (fun ω => (quotientWeight_limit ω).comp hs))
    (fun n => (quotientWeight_integrable μ _).aestronglyMeasurable)
  have hl := ENNReal.tendsto_ofReal (((quotient_limit hj).comp hs).norm.pow 2)
  have he (n : ℕ) : (∫⁻ ω, ‖quotientWeight (s n) ω‖ₑ ∂μ) =
      ENNReal.ofReal (‖quotient D x (s n)‖^2) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (quotientWeight_integrable μ _),
      ← quotient_norm h (s n)]
    simp_rw [Real.norm_of_nonneg (quotientWeight_nonneg _ _)]
  simp_rw [he]
  exact hl.liminf_eq.trans_ne ENNReal.ofReal_ne_top

/-- The time derivative has frequency law ω² times that of the
density, without any prior assumption on the generator norm. -/
theorem current_correlation (h : ∀ t : ℝ, ⟪x, D.U t x⟫_ℂ = charFun μ t)
    (hj : HasDerivAt (fun t => D.U t x) j 0) (t : ℝ) :
    ⟪j, D.U t j⟫_ℂ = charFun (currentLaw μ) t := by
  have hl := quotient_limit hj
  have hc := hl.inner (𝕜 := ℂ) (((D.U t).continuous.tendsto j).comp hl)
  refine tendsto_nhds_unique (hc.congr' ?_) (currentLaw_charFun_limit (second_moment h hj) t)
  exact Eventually.of_forall (fun s => quotient_correlation h s t)

def regularized (D : Dynamics E) (j : E) (η : ℝ) :=
  ∫ t in Set.Ioi (0:ℝ), Real.exp (-η*t) * (⟪j, D.U t j⟫_ℂ).re

theorem regularized_eq (h : ∀ t : ℝ, ⟪x, D.U t x⟫_ℂ = charFun μ t)
    (hj : HasDerivAt (fun t => D.U t x) j 0) (hη : 0 < η) :
    regularized D j η = response μ η := by
  have := currentLaw_finite (second_moment h hj)
  simp only [regularized, current_correlation h hj, response_laplace μ hη]

theorem integrated_current (h : ∀ t : ℝ, ⟪x, D.U t x⟫_ℂ = charFun μ t)
    (hj : HasDerivAt (fun t => D.U t x) j 0)
    (hflow : ∀ t : ℝ, 0 ≤ t → ‖D.U t x - x‖^2 ≤ C * (1+t)^(2*δ) * W)
    (hδ : 0 ≤ δ) (hδ' : δ < 1/2) (hη : 0 < η) (hη' : η ≤ 1) :
    0 ≤ regularized D j η ∧ regularized D j η ≤ 4*C*η^(1-2*δ)*W ∧
      (currentLaw μ).real (Set.Icc (-η) η) ≤ 8*C*η^(2-2*δ)*W ∧
      waveMass μ η ≤ 8*C*η^(-(2*δ))*W := by
  have hf : SmallFlow μ C δ W := fun t ht => (flow_eq h t).trans_le (hflow t ht)
  rw [regularized_eq h hj hη, currentLaw_window]
  exact ⟨response_nonneg μ hη.le, hf.transport hδ hδ' hη hη'⟩

end Mbl.Transport
