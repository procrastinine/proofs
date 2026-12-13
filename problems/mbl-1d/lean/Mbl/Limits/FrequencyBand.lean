module

public import Mbl.Limits.BandStep
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Spectral weight away from zero for an almost conserved vector

Suppose a single orbit has a scalar frequency law. For every vector in
the domain of the generator, the square root of the spectral mass above
a positive threshold is bounded by the approximation error plus the
generator norm divided by that threshold. The proof also controls the
quadratic moment of frequencies below threshold and needs no law for
the trial vector.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Band

lemma optimized {a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ c : ℝ, 0 < c → v ≤ (1+c)*a^2 + (1+c⁻¹)*b^2) :
    v ≤ (a+b)^2 := by
  have ht : Tendsto (fun ε : ℝ => (a+ε+(b+ε))^2) (𝓝[>] 0) (𝓝 ((a+b)^2)) := by
    have hc : Continuous (fun ε : ℝ => (a+ε+(b+ε))^2) := by fun_prop
    simpa only [ContinuousWithinAt, add_zero] using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let c := (b+ε)/(a+ε)
  have hc : 0 < c := by unfold c; positivity
  calc
    v ≤ _ := h c hc
    _ ≤ (1+c)*(a+ε)^2 + (1+c⁻¹)*(b+ε)^2 := by gcongr <;> linarith
    _ = _ := by
      have h1 : 0 < a+ε := by positivity
      have h2 : 0 < b+ε := by positivity
      unfold c
      field_simp
      ring

end Band

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Dynamics E} {x q v : E} {ν : ProbabilityMeasure ℝ} {w c : ℝ}

/-- The domain condition is the existence of the strong derivative at zero. -/
theorem HasLaw.penalty_generator (h : D.HasLaw x ν) (hw : 0 < w) (hc : 0 < c)
    (hv : HasDerivAt (fun t => D.U t q) v 0) :
    (∫ ω, Band.kernel 0 w ω ∂(ν : Measure ℝ)) ≤
      (1+c)*‖x-q‖^2 + (1+c⁻¹)*(‖v‖/w)^2 := by
  have hd : Tendsto (fun t : ℝ => t⁻¹ • (D.U t q - q)) (𝓝[>] 0) (𝓝 v) := by
    simpa only [zero_add, D.zero] using hv.tendsto_slope_zero_right
  apply le_of_tendsto_of_tendsto (Band.kernel_limit ν w)
    ((((hd.norm.div_const w).pow 2).const_mul (1+c⁻¹)).const_add ((1+c)*‖x-q‖^2))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  apply (h.penalty_step ht hw hc q).trans_eq
  rw [penalty, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  ring

/-- A capped second moment, including the full mass outside the band. -/
theorem HasLaw.quadratic_cutoff (h : D.HasLaw x ν) (hw : 0 < w)
    (hv : HasDerivAt (fun t => D.U t q) v 0) :
    √(∫ ω, min 1 ((ω/w)^2) ∂(ν : Measure ℝ)) ≤ ‖x-q‖ + ‖v‖/w := by
  rw [Real.sqrt_le_left (by positivity)]
  have hu := Band.optimized (norm_nonneg (x-q)) (div_nonneg (norm_nonneg v) hw.le)
    (fun _ hc => h.penalty_generator hw hc hv)
  simpa only [Band.kernel, zero_mul, Real.sinc_zero, mul_one] using hu

/-- Frequency-band estimate for general strongly continuous unitary
dynamics and an arbitrary trial vector in the generator domain. -/
theorem HasLaw.frequency_band (h : D.HasLaw x ν) (hw : 0 < w)
    (hv : HasDerivAt (fun t => D.U t q) v 0) :
    √((ν : Measure ℝ).real {ω | w ≤ |ω|}) ≤ ‖x-q‖ + ‖v‖/w := by
  refine (Real.sqrt_le_sqrt (Band.mass_le ν hw)).trans ?_
  simpa only [Band.kernel, zero_mul, Real.sinc_zero, mul_one] using h.quadratic_cutoff hw hv

end Dynamics

end Mbl.Limits
