module

public import Mbl.Limits.LocalSpectrum

/-!
# A lower bound in the closed frequency window

The trial vector is rescaled by the complex overlap itself. This
retains the measured phase and avoids a spectral representation for
the trial orbit. Only the normalized probe needs a scalar law.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {x A v : E} {T f R : ℝ}

private lemma near_trial (hx : ‖x‖^2 = 1) (hR : 0 < R) (ha : ‖A‖^2 ≤ R) :
    ‖x - (⟪A,x⟫_ℂ / (R : ℂ)) • A‖ ≤ 1 - ‖⟪A,x⟫_ℂ‖^2 / (2 * R) := by
  let p := ⟪A,x⟫_ℂ
  have hcross : (⟪x,(p / (R : ℂ)) • A⟫_ℂ).re = ‖p‖^2 / R := by
    rw [inner_smul_right, ← inner_conj_symm]
    change ((p / (R : ℂ)) * conj p).re = _
    rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have hs : ‖x - (p / (R : ℂ)) • A‖^2 ≤ 1 - ‖p‖^2 / R := by
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hcross, hx,
      norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, mul_pow]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (sq_nonneg (‖p‖ / R)))).trans ?_
    exact le_of_eq (by field_simp; ring)
  have hq := sq_nonneg (‖x - (p / (R : ℂ)) • A‖ - 1)
  change ‖x - (p / (R : ℂ)) • A‖ ≤ 1 - ‖p‖^2 / (2 * R)
  rw [show ‖p‖^2 / (2 * R) = ‖p‖^2 / R / 2 by ring]
  linarith

variable [CompleteSpace E] {ν : ProbabilityMeasure ℝ} {w : ℝ}

/-- Low-frequency mass of a unit vector. No phase condition is imposed
on the overlap with A and the spectrum may have a continuous part. -/
theorem HasLaw.slow_band (h : D.HasLaw x ν)
    (hv : HasDerivAt (fun t => D.U t A) v 0) (hw : 0 < w)
    (hf : 0 < f) (hR : 0 < R) (ha : ‖A‖^2 ≤ R)
    (ho : f ≤ ‖⟪A,x⟫_ℂ‖) (he : ‖v‖ / w ≤ f / 4) :
    f^2 / (4 * R) ≤ (ν : Measure ℝ).real (Set.Icc (-w) w) := by
  have hx : ‖x‖^2 = 1 := by
    have h₀ := h 0
    rw [D.zero, inner_self_eq_norm_sq_to_K, charFun_zero] at h₀
    apply Complex.ofReal_injective
    simpa using h₀
  let p := ⟪A,x⟫_ℂ
  let c := p / (R : ℂ)
  have hc : HasDerivAt (fun t => D.U t (c • A)) (c • v) 0 := by
    simpa only [map_smul, Pi.smul_def] using hv.const_smul c
  let S := {ω : ℝ | w ≤ |ω|}
  have hsmall : √((ν : Measure ℝ).real S) ≤ 1 - ‖p‖^2 / (4 * R) := by
    refine (h.frequency_band hw hc).trans ?_
    rw [norm_smul, mul_div_assoc]
    have hn : ‖c‖ = ‖p‖ / R := by
      rw [show c = p / (R : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR]
    rw [hn]
    refine (add_le_add (near_trial hx hR ha)
      (mul_le_mul_of_nonneg_left (he.trans (div_le_div_of_nonneg_right ho (by norm_num)))
        (by positivity : 0 ≤ ‖p‖ / R))).trans ?_
    unfold p
    exact le_of_eq (by ring)
  have hm : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hp : (ν : Measure ℝ).real S ≤ √((ν : Measure ℝ).real S) := by
    have h1 := Real.sqrt_le_one.mpr (measureReal_le_one (μ := (ν : Measure ℝ)) (s := S))
    nlinarith [Real.sqrt_nonneg ((ν : Measure ℝ).real S), Real.sq_sqrt
      (measureReal_nonneg (μ := (ν : Measure ℝ)) (s := S))]
  have hi : Sᶜ ⊆ Set.Icc (-w) w := by
    intro z hz
    exact abs_le.mp (lt_of_not_ge hz).le
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hf.le ho 2)
    (by positivity : 0 ≤ 4 * R)).trans (le_trans ?_ (measureReal_mono hi))
  rw [measureReal_compl hm, show (ν : Measure ℝ).real Set.univ = 1 by simp]
  unfold p at hsmall
  linarith

end Dynamics

end Mbl.Limits
