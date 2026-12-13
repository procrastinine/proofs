module

public import Quench.Response.ReciprocalGrid

/-!
# Integer thermal harmonics determine an even trace

Only the mass and the Laplace values at positive integers are needed.
We turn the Laplace values into moments by weighting time with exp(−t)
and separating positive times by the bounded coordinate exp(−t).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Quench.Thermal

structure Trace (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  even : ∀ t, f (-t) = f t
  bounded : ∃ B : ℝ, ∀ t, |f t| ≤ B

def laplaceSample (f : ℝ → ℝ) (r : ℝ) := ∫ t in Ioi (0:ℝ), decay r t * f t

def harmonic (f : ℝ → ℝ) (m : ℕ) :=
  if m = 0 then f 0 else f 0 - (m:ℝ) * laplaceSample f m

theorem harmonic_zero (f : ℝ → ℝ) : harmonic f 0 = f 0 := ite_eq_left rfl

variable {f g : ℝ → ℝ} {r B : ℝ}

theorem Trace.laplace_integrable (hf : Trace f) (hr : 0 < r) :
    IntegrableOn (fun t => decay r t * f t) (Ioi 0) volume := by
  obtain ⟨D,hD⟩ := hf.bounded
  exact (decay_integrable hr 0).mul_bdd hf.continuous.aestronglyMeasurable
    (ae_of_all _ hD)

private def clock (t : ℝ) := Real.exp (-max t 0)

private theorem clock_continuous : Continuous clock := by unfold clock;fun_prop

private theorem clock_range (t : ℝ) : clock t ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

private def timeWeight (B : ℝ) (f : ℝ → ℝ) (t : ℝ) := decay 1 t * (B+f t)

private theorem Trace.weighted (hf : Trace f) (B : ℝ) :
    IntegrableOn (timeWeight B f) (Ioi 0) volume := by
  unfold timeWeight
  simp only [mul_add]
  exact ((decay_integrable one_pos 0).mul_const _).add (hf.laplace_integrable one_pos)

private theorem timeWeight_nonneg (hb : ∀ t, |f t| ≤ B) (t : ℝ) :
    0 ≤ timeWeight B f t :=
  mul_nonneg (decay_pos _ _).le (by linarith [(abs_le.mp (hb t)).1])

private def traceMeasure (B : ℝ) (f : ℝ → ℝ) :=
  (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (timeWeight B f t))

private theorem Trace.weight_measurable (hf : Trace f) (B : ℝ) :
    Measurable (fun t => ENNReal.ofReal (timeWeight B f t)) := by
  have := hf.continuous
  unfold timeWeight decay
  fun_prop

private theorem Trace.moment (hf : Trace f) (hb : ∀ t, |f t| ≤ B) (m n : ℕ) :
    (∫ t, clock t ^ m * clock (-t) ^ n ∂traceMeasure B f) =
      (∫ t in Ioi (0:ℝ), decay (m+1) t * B) + laplaceSample f (m+1) := by
  have hp : 0 < (m:ℝ)+1 := by positivity
  rw [traceMeasure, integral_withDensity_eq_integral_toReal_smul (hf.weight_measurable B)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),laplaceSample,
    ← integral_add ((decay_integrable hp 0).mul_const B) (hf.laplace_integrable hp)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp only
  rw [ENNReal.toReal_ofReal (timeWeight_nonneg hb t)]
  simp only [smul_eq_mul,timeWeight,clock,
    max_eq_left ht'.le,max_eq_right (neg_nonpos.mpr ht'.le),neg_zero,Real.exp_zero,one_pow,
    mul_one,← Real.exp_nat_mul,decay]
  rw [mul_right_comm,← Real.exp_add,show -(1:ℝ)*t + m * -t = -(m+1)*t by ring,mul_add]

theorem Trace.ext (hf : Trace f) (hg : Trace g) (he : ∀ m, harmonic f m = harmonic g m) :
    f = g := by
  have hz : f 0 = g 0 := he 0
  have hl (m : ℕ) : laplaceSample f (m+1) = laplaceSample g (m+1) := by
    have ht := he (m+1)
    rw [harmonic,harmonic,ite_eq_right (Nat.succ_ne_zero _),ite_eq_right (Nat.succ_ne_zero _),hz,
      Nat.cast_add,Nat.cast_one] at ht
    exact mul_left_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0) (by linarith)
  obtain ⟨B,hB⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hg.bounded
  let M := max B D
  have h₁ (t) : |f t| ≤ M := (hB t).trans (le_max_left _ _)
  have h₂ (t) : |g t| ≤ M := (hD t).trans (le_max_right _ _)
  have : IsFiniteMeasure (traceMeasure M f) :=
    isFiniteMeasure_withDensity (hf.weighted M).lintegral_lt_top.ne
  have : IsFiniteMeasure (traceMeasure M g) :=
    isFiniteMeasure_withDensity (hg.weighted M).lintegral_lt_top.ne
  have h : traceMeasure M f = traceMeasure M g := by
    apply moments_ext (unitTest clock clock_continuous clock_range)
      (unitTest (fun t => clock (-t)) (clock_continuous.comp continuous_neg) (fun _ => clock_range _))
    · intro s t h₃ h₄
      simp only [unitTest_apply,clock,Real.exp_eq_exp,neg_inj] at h₃ h₄
      have hm (u : ℝ) : max u 0 - max (-u) 0 = u := by
        rcases le_total u 0 with hu|hu
        · rw [max_eq_right hu,max_eq_left (neg_nonneg.mpr hu)];ring
        · rw [max_eq_left hu,max_eq_right (neg_nonpos.mpr hu),sub_zero]
      exact (hm s).symm.trans ((congrArg₂ (·-·) h₃ h₄).trans (hm t))
    · intro m n
      exact (hf.moment h₁ m n).trans ((congrArg (_+·) (hl m)).trans (hg.moment h₂ m n).symm)
  have ha := (withDensity_eq_iff_of_sigmaFinite (hf.weight_measurable M).aemeasurable
    (hg.weight_measurable M).aemeasurable).mp h
  have ht : EqOn f g (Ioi 0) := by
    refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hf.continuous.continuousOn
      hg.continuous.continuousOn (by rw [isOpen_Ioi.interior_eq];exact subset_closure)
    filter_upwards [ha] with t ht
    have hh := congrArg ENNReal.toReal ht
    simp only [ENNReal.toReal_ofReal (timeWeight_nonneg h₁ _),
      ENNReal.toReal_ofReal (timeWeight_nonneg h₂ _)] at hh
    exact add_left_cancel (mul_left_cancel₀ (decay_pos 1 t).ne' hh)
  ext1 t
  rcases lt_trichotomy 0 t with hp|rfl|hn
  · exact ht hp
  · exact hz
  · simpa only [hf.even,hg.even] using ht (show -t ∈ Ioi (0:ℝ) from neg_pos.mpr hn)

theorem laplace_scale (f : ℝ → ℝ) (hr : 0 < r) :
    r * laplaceSample f r = ∫ t in Ioi (0:ℝ), decay 1 t * f (t/r) := by
  have h := integral_comp_mul_left_Ioi (fun t => decay 1 t * f (t/r)) 0 hr
  simp only [mul_zero,smul_eq_mul,mul_div_cancel_left₀ _ hr.ne'] at h
  rw [← mul_inv_cancel_left₀ hr.ne' (∫ t in Ioi (0:ℝ), decay 1 t * f (t/r)),← h]
  simp [laplaceSample,decay]

theorem Trace.decay (hf : Trace f) : Tendsto (harmonic f) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := hf.bounded
  have hc := hf.continuous
  have hi : Tendsto (fun m : ℕ => ∫ t in Ioi (0:ℝ), Quench.decay 1 t * f (t/m)) atTop
      (𝓝 (∫ t in Ioi (0:ℝ), Quench.decay 1 t * f 0)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun _ => by unfold Quench.decay; fun_prop)
      ((decay_integrable one_pos 0).mul_const D) (fun _ => ae_of_all _ fun t => ?_)
      (ae_of_all _ fun t => ?_)
    · rw [norm_mul,Real.norm_of_nonneg (decay_pos _ _).le]
      exact mul_le_mul_of_nonneg_left (hD _) (decay_pos _ _).le
    · exact (((hf.continuous.tendsto 0).comp (tendsto_const_nhds.div_atTop
        tendsto_natCast_atTop_atTop))).const_mul _
  rw [integral_mul_const,decay_integral one_pos,show Quench.decay 1 0 = 1 by
    simp [Quench.decay],div_one,one_mul] at hi
  have hu := (tendsto_const_nhds (x := f 0)).sub hi
  rw [sub_self] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [harmonic,ite_eq_right hm.ne',laplace_scale f (by positivity : 0 < (m:ℝ))]

end Quench.Thermal
end
