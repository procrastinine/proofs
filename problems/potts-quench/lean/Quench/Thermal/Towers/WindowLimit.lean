module

public import Quench.Thermal.Towers.Window

/-!
# Removing the angular cutoff

Pointwise convergence of the window gives the shifted sinc. The
uniform inverse-frequency estimate proved for the window allows
removal of the cutoff against every subcritical spectrum.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

open MeasureTheory intervalIntegral
open scoped ContDiff

def shiftedWave (n : ℕ) (a z : ℝ) := halfWave n (a+z)

theorem cosine_formula (y : ℝ) :
    (∫ x in (0:ℝ)..π, cos (y*x)) / π = sinc (π*y) := by
  have hp := pi_pos
  by_cases hy : y = 0
  · simp [hy,hp.ne']
  rw [sinc_of_ne_zero (mul_ne_zero hp.ne' hy),integral_comp_mul_left cos hy,
    integral_cos,mul_zero,sin_zero,sub_zero,smul_eq_mul,mul_comm y π]
  field_simp

theorem halfWave_limit (y : ℝ) :
    Tendsto (fun n => halfWave n y) atTop (𝓝 (sinc (π*y))) := by
  rw [← cosine_formula]
  unfold halfWave
  refine Tendsto.div_const (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (1:ℝ)) ?_ ?_ (continuous_const.intervalIntegrable _ _) ?_) _
  · exact .of_forall fun n => ((window_continuous n).mul
      (continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · refine .of_forall fun n => ae_of_all _ fun x _ => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (window_nonneg _ _)]
    exact (mul_le_of_le_one_right (window_nonneg _ _) (abs_cos_le_one _)).trans (window_le _ _)
  have he : ∀ᵐ x : ℝ, x ≠ π := by rw [ae_iff];simp
  filter_upwards [he] with x hx h
  rw [uIoc_of_le pi_pos.le] at h
  simpa only [one_mul] using
    (window_limit (show x ∈ Ioo (0:ℝ) π from ⟨h.1,lt_of_le_of_ne h.2 hx⟩)).mul_const (cos (y*x))

theorem shifted_decay (o : Offsets) {v : ℝ} (hv : v ≤ 1) (n : ℕ) (a : ℝ) :
    o.Decay v (shiftedWave n a) (2+|a|) :=
  o.decay_of_first hv a (fun _ => halfWave_le n _) fun _ => halfWave_decay n _

theorem Samples.harmonics {o : Offsets} {ν μ : Matrix} {v : ℝ} (h : Samples o ν μ v)
    (hf : ∀ n m : ℕ, ∀ a b, response o ν μ (-1) 1 (shiftedWave n a) (shiftedWave m b) = 0) :
    Harmonics o ν μ := by
  intro a b
  have hh (m : ℕ) : response o ν μ (-1) 1 (Offsets.raw a) (shiftedWave m b) = 0 := by
    have ht := h.limit (F := fun n => shiftedWave n a) (K := Offsets.raw a)
      (fun n => shifted_decay o h.lt.le n a) (fun _ z _ => halfWave_limit (a+z))
      (show o.Valid v (shiftedWave m b) from ⟨_,by positivity,shifted_decay o h.lt.le m b⟩) (-1) 1
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (hf n m a b).symm)
  rw [h.symm]
  have ht := h.limit (F := fun n => shiftedWave n b) (K := Offsets.raw b)
    (fun n => shifted_decay o h.lt.le n b) (fun _ z _ => halfWave_limit (b+z))
    (o.raw_valid h.lt.le a) 1 (-1)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun m => ?_)
  rw [h.symm,hh]

theorem even_cosine (n : ℕ) (y : ℝ) :
    (∫ x in -π..π, window n x * cos (y*x)) = 2*π * halfWave n y := by
  have hh : Continuous (fun x => window n x * cos (y*x)) :=
    (window_continuous n).mul (continuous_cos.comp (continuous_const.mul continuous_id))
  have ht := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := π)
    (fun x => window n x * cos (y*x))
  simp only [window_even,mul_neg,cos_neg,neg_zero] at ht
  rw [← integral_add_adjacent_intervals (hh.intervalIntegrable (-π) 0)
    (hh.intervalIntegrable 0 π),← ht,halfWave]
  have hp := pi_pos
  field_simp
  ring

theorem odd_zero {f : ℝ → ℝ} (h : ∀ x, f (-x) = -f x) : (∫ x in -π..π, f x) = 0 := by
  have hh := intervalIntegral.integral_comp_neg (a := -π) (b := π) f
  simp only [h,intervalIntegral.integral_neg,neg_neg] at hh
  linarith

end Quench.Tower
end
