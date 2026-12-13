import Kpz.Profile.WaveUniformTrace

/-!
# A disk estimate with a uniform bound on the boundary

When all angles have the same upper bound on the size, the
integrability and comparison needed for the disk follow directly.
The trace normalization then costs at most a factor of two in
every dimension greater than one.
-/

noncomputable section

open Matrix Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [SFinite μ]
  {R C s : ℝ} {B : Ξ → SquareMatrix n} {W : Ξ → ℂ → SquareMatrix n}

theorem boundary_constant (h : MatrixInput μ R B W) (hr : 0 < R)
    (hb : ∀ θ ∈ Icc (0:ℝ) π,
      Integrable (fun y => stretchSq (W y (Arc.arc θ))) μ ∧
      size μ (fun y => W y (Arc.arc θ)) ≤ C) :
    √(∫ y, work (B y) ∂μ) ≤ 2/R*C := by
  have hd : MatrixData μ R B W := ⟨h,fun θ ht => (hb θ ht).1⟩
  let f := slopes B
  let g := boundaryLogs W
  have hs : Spectrum μ n R f g := hd.spectrum hr
  have hc (θ : ℝ) (ht : θ ∈ Icc (0:ℝ) π) : rankSize μ n (g θ)*sin θ ≤ C := by
    refine (mul_le_of_le_one_right (rankSize_nonneg _ _ _) (sin_le_one _)).trans ?_
    rw [show g θ = boundaryLogs W θ by rfl,hd.arc_size hr ht]
    exact (hb θ ht).2
  have hi : IntervalIntegrable (fun θ => rankSize μ n (g θ)*sin θ) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
    refine (integrable_const (μ := semicircle) C).mono'
      ((hs.measurable.mul continuous_sin.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=π))] with θ ht
    have hθ := Ioc_subset_Icc_self ht
    rw [Real.norm_of_nonneg (mul_nonneg (rankSize_nonneg _ _ _) (sin_nonneg_of_mem_Icc hθ))]
    exact hc θ hθ
  have ht : Readout μ n R f g :=
    ⟨hs.derivative,hs.boundary,hs.arcs,hs.mixed hi,hi,hs.data.mono fun _ hξ => hξ.majorant hr⟩
  rw [← hd.centre_size hr,Real.sqrt_sq (rankSize_nonneg _ _ _)]
  refine (ht.disk hr).trans ?_
  have hv : IntervalIntegrable (fun _ => C) volume 0 π := continuous_const.intervalIntegrable _ _
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on pi_pos.le hi hv hc) (by positivity : 0 ≤ 2/(π*R))).trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp

theorem normalized_boundary (h : MatrixInput μ R B W) (hr : 0 < R) (hn : 1 < n)
    (hh : (∫ y, work (B y) ∂μ) / n = (1-((n:ℝ)^2)⁻¹)*s^2)
    (hb : ∀ θ ∈ Icc (0:ℝ) π,
      Integrable (fun y => stretchSq (W y (Arc.arc θ))) μ ∧
      size μ (fun y => W y (Arc.arc θ)) ≤ C*√n) :
    s ≤ 4/R*C := by
  have hp : 0 < (n:ℝ) := by positivity
  have hl : 1/4 ≤ 1-((n:ℝ)^2)⁻¹ := by
    have h₂ : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have h₃ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^2)
      (pow_le_pow_left₀ (by norm_num) h₂ 2)
    rw [one_div] at h₃
    linarith only [h₃]
  have hs : s/2*√n ≤ √(∫ y, work (B y) ∂μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt hp.le]
    rw [div_eq_iff hp.ne'] at hh
    rw [hh]
    exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg s)]) hp.le
  have hv := hs.trans (boundary_constant h hr hb)
  rw [← mul_assoc] at hv
  have h₂ := le_of_mul_le_mul_right hv (Real.sqrt_pos.mpr hp)
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
