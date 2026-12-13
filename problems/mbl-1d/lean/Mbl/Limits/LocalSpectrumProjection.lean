module

public import Mbl.Limits.LocalSpectrumCharge
public import Mbl.Limits.LocalSpectrumLaplace
public import Mathlib.MeasureTheory.Measure.Sub

/-!
# Removing the contribution of energy from a spectral window

If a conserved component is removed from a probe, its corrected
spectral law is constructed by subtracting a point mass. The estimate
on the remainder applies to any conserved vector, including energy in
a finite thermal system.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {x A v : E} {T f R : ℝ}

open Slow Mbl.Transport Mbl.LateTime

variable [CompleteSpace E] {μ : Measure ℝ} [IsFiniteMeasure μ] {η B : ℝ}

private lemma point_below (hx : 0 < ‖x‖)
    (hμ : ∀ t, ⟪x,D.U t x⟫_ℂ = charFun μ t)
    (ha : A ∈ D.fixed) (ho : ⟪x-A,A⟫_ℂ = 0) :
    ENNReal.ofReal (‖A‖^2) • Measure.dirac (0 : ℝ) ≤ μ := by
  have hm : ‖A‖^2 ≤ μ.real {0} := by
    rw [← memory_eq_mass hx hμ, remove_memory ha ho, memory]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hd := ENNReal.ofReal_le_ofReal hm
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hd
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
  by_cases hz : 0 ∈ S
  · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
    exact hd.trans (measure_mono (Set.singleton_subset_iff.mpr hz))
  rw [Set.indicator_of_notMem hz, mul_zero]
  exact bot_le

/-- An explicit frequency measure for the residual vector, with exactly
the prescribed amount subtracted from every window containing zero. -/
theorem remove_law (hx : 0 < ‖x‖)
    (hμ : ∀ t, ⟪x,D.U t x⟫_ℂ = charFun μ t)
    (ha : A ∈ D.fixed) (ho : ⟪x-A,A⟫_ℂ = 0) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧
      (∀ t, ⟪x-A,D.U t (x-A)⟫_ℂ = charFun ν t) ∧
      μ = ν + ENNReal.ofReal (‖A‖^2) • Measure.dirac (0 : ℝ) ∧
      ∀ S : Set ℝ, 0 ∈ S → μ.real S = ν.real S + ‖A‖^2 := by
  let δ := ENNReal.ofReal (‖A‖^2) • Measure.dirac (0 : ℝ)
  have hδ : δ ≤ μ := point_below hx hμ ha ho
  let _ : IsFiniteMeasure δ := isFiniteMeasure_of_le μ hδ
  let ν := μ - δ
  have he : μ = ν + δ := (Measure.sub_add_cancel_of_le hδ).symm
  refine ⟨ν,inferInstance,?_,he,?_⟩
  · intro t
    have hf := hμ t
    rw [remove_correlation ha ho, he, charFun_phase,
      integral_add_measure (phase_integrable ν t) (phase_integrable δ t),
      ← charFun_phase] at hf
    have hz : (∫ ω, phase ω t ∂δ) = ((‖A‖^2 : ℝ) : ℂ) := by
      unfold δ
      rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
        integral_dirac, phase_zero, Complex.real_smul, mul_one]
    rw [hz] at hf
    exact add_right_cancel hf
  intro S hS
  have hz : δ.real S = ‖A‖^2 := by
    unfold δ
    rw [measureReal_def, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hS, mul_one,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [he, measureReal_add_apply, hz]

/-- The exact projected-charge correction is valid simultaneously
at all times and all frequency resolutions. -/
theorem SlowWindows.off_charge (h : D.SlowWindows x η B μ)
    (hμ : ∀ t, ⟪x,D.U t x⟫_ℂ = charFun μ t) {H : E} (hH : H ∈ D.fixed) :
    let z := x - (Submodule.span ℂ {H}).starProjection x
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧
      (∀ t, ⟪z,D.U t z⟫_ℂ = charFun ν t) ∧
      ∀ T : ℝ, 1 ≤ T →
        B / loss η T - ‖⟪H,x⟫_ℂ‖^2 / ‖H‖^2 ≤ ‖D.mean 0 T z‖^2 ∧
        B / loss η T - ‖⟪H,x⟫_ℂ‖^2 / ‖H‖^2 ≤ ν.real (Set.Icc (-T⁻¹) T⁻¹) := by
  let W := Submodule.span ℂ {H}
  let A := W.starProjection x
  have ha : A ∈ D.fixed := (Submodule.span_singleton_le_iff_mem H D.fixed).mpr
    hH (W.starProjection_apply_mem x)
  have ho : ⟪x-A,A⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero x A (W.starProjection_apply_mem x)
  obtain ⟨ν,hν,hh,_,he⟩ := remove_law h.time.probe_pos hμ ha ho
  refine ⟨ν,hν,hh,fun T hT => ?_⟩
  have hp := zero_lt_one.trans_le hT
  have hw : 0 ∈ Set.Icc (-T⁻¹) T⁻¹ :=
    ⟨neg_nonpos.mpr (inv_pos.mpr hp).le,(inv_pos.mpr hp).le⟩
  have hw₁ := h.time.window T hT
  have hw₂ := h.band T hT
  rw [remove_average ha ho hp] at hw₁
  rw [he _ hw] at hw₂
  rw [← charge_weight]
  exact ⟨sub_le_iff_le_add.mpr hw₁,sub_le_iff_le_add.mpr hw₂⟩

/-- An extensive energy variance and a bounded mixed covariance give
an inverse-volume correction after projection off the centered energy. -/
theorem SlowWindows.off_energy (h : D.SlowWindows x η B μ)
    (hμ : ∀ t, ⟪x,D.U t x⟫_ℂ = charFun μ t) {H : E} (hH : H ∈ D.fixed)
    {L b K : ℝ} (hL : 0 < L) (hb : 0 < b) (hc : ‖⟪H,x⟫_ℂ‖ ≤ K)
    (hv : b * L ≤ ‖H‖^2) :
    let z := x - (Submodule.span ℂ {H}).starProjection x
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧
      (∀ t, ⟪z,D.U t z⟫_ℂ = charFun ν t) ∧
      ∀ T : ℝ, 1 ≤ T →
        B / loss η T - (K^2 / b) / L ≤ ‖D.mean 0 T z‖^2 ∧
        B / loss η T - (K^2 / b) / L ≤ ν.real (Set.Icc (-T⁻¹) T⁻¹) := by
  obtain ⟨ν,hν,hh,he⟩ := h.off_charge hμ hH
  refine ⟨ν,hν,hh,fun T hT => ?_⟩
  have hk : ‖⟪H,x⟫_ℂ‖^2 / ‖H‖^2 ≤ (K^2 / b) / L := by
    rw [div_div]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2)
      (sq_nonneg _)).trans (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hb hL) hv)
  exact ⟨(sub_le_sub le_rfl hk).trans (he T hT).1, (sub_le_sub le_rfl hk).trans (he T hT).2⟩

end Dynamics

end Mbl.Limits
