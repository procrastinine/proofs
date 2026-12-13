module

public import Quench.Response.EnergyIntegral

/-!
# Changing drift after integrating in time

A phase that encodes the drift multiplies the instantaneous rate. We can equally
apply it to a primitive by integrating by parts. In this form the operation commutes
with the frequency integral even when the instantaneous frequency integral would
fail to converge absolutely.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex

namespace Quench

def driftPrimitive (a : ℝ) (G : ℝ → ℂ) (s : ℝ) :=
  wave a s * G s - a * I * ∫ t in Ioo 0 s, wave a t * G t

theorem wave_continuous (a : ℝ) : Continuous (wave a) := by unfold wave; fun_prop

theorem wave_deriv (a t : ℝ) : HasDerivAt (wave a) (a * I * wave a t) t := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (a : ℂ)).mul_const I).cexp
  unfold wave
  simpa only [ofRealCLM_apply, ofReal_one, mul_one, mul_comm (exp _) (↑a * I),
    ofReal_mul] using h

theorem primitive_triangle {f h : ℝ → ℂ} {s : ℝ}
    (hf : IntegrableOn f (Ioo 0 s) volume) (hh : IntegrableOn h (Ioo 0 s) volume) :
    (∫ t in Ioo 0 s, h t * primitive f t) =
      ∫ u in Ioo 0 s, (∫ t in Ioo u s, h t) * f u := by
  let F := fun t u : ℝ => if u < t then h t * f u else 0
  let ν := volume.restrict (Ioo (0:ℝ) s)
  have hi : Integrable (Function.uncurry F) (ν.prod ν) :=
    (Integrable.mul_prod hh hf).indicator (measurableSet_lt measurable_snd measurable_fst)
  calc
    _ = ∫ t, ∫ u, F t u ∂ν ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have he : F t = (Iio t).indicator (fun u => h t * f u) := rfl
      unfold ν
      rw [he, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioo, min_eq_left ht.2.le, integral_const_mul, primitive,
        intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
    _ = ∫ u, ∫ t, F t u ∂ν ∂ν := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have he : (fun t => F t u) = (Ioi u).indicator (fun t => h t * f u) := rfl
      unfold ν
      rw [he, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Ioi_inter_Ioo, max_eq_left hu.1.le, integral_mul_const]

theorem primitive_drift {f : ℝ → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hf : IntegrableOn f (Ioo 0 s) volume) (a : ℝ) :
    driftPrimitive a (primitive f) s = ∫ t in (0:ℝ)..s, wave a t * f t := by
  let h := fun t => (a : ℂ) * I * wave a t
  have hc : Continuous h := continuous_const.mul (wave_continuous a)
  have hi := hc.integrableOn_Icc (a := 0) (b := s) (μ := volume)
  have e := primitive_triangle hf (hi.mono_set Ioo_subset_Icc_self)
  have hL : (∫ t in Ioo 0 s, h t * primitive f t) =
      (a : ℂ) * I * ∫ t in Ioo 0 s, wave a t * primitive f t := by
    simp only [h, mul_assoc (↑a * I), integral_const_mul]
  have hR : (∫ u in Ioo 0 s, (∫ t in Ioo u s, h t) * f u) =
      ∫ u in Ioo 0 s, wave a s * f u - wave a u * f u := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    dsimp only
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := wave a) (fun t _ => wave_deriv a t)
        (hc.intervalIntegrable _ _), sub_mul]
  have hj := Integrable.bdd_mul hf (wave_continuous a).aestronglyMeasurable
    (ae_of_all _ fun t => (norm_wave a t).le)
  rw [hL, hR, integral_sub (Integrable.const_mul hf _) hj, integral_const_mul] at e
  rw [driftPrimitive, e, primitive, intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  abel

theorem driftPrimitive_const_mul (a s : ℝ) (c : ℂ) (G : ℝ → ℂ) :
    driftPrimitive a (fun t => c * G t) s = c * driftPrimitive a G s := by
  simp only [driftPrimitive, mul_left_comm (wave a _) c, integral_const_mul]
  ring

theorem driftPrimitive_congr {s : ℝ} (hs : 0 < s) {f g : ℝ → ℂ}
    (he : EqOn f g (Ioi 0)) (a : ℝ) : driftPrimitive a f s = driftPrimitive a g s := by
  rw [driftPrimitive, driftPrimitive, he (show s ∈ Ioi 0 from hs)]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioo (fun t ht => congrArg (wave a t * ·) (he ht.1))

theorem driftPrimitive_integral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    {H : ℝ → Ω → ℂ} {s : ℝ} (hi : Integrable (H s) ν)
    (hj : Integrable (Function.uncurry H) ((volume.restrict (Ioo 0 s)).prod ν)) (a : ℝ) :
    Integrable (fun w => driftPrimitive a (fun t => H t w) s) ν ∧
    driftPrimitive a (fun t => ∫ w, H t w ∂ν) s =
      ∫ w, driftPrimitive a (fun t => H t w) s ∂ν := by
  let F := fun t w => wave a t * H t w
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Ioo 0 s)).prod ν) :=
    hj.bdd_mul ((wave_continuous a).measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => (norm_wave a p.1).le)
  have h1 := hi.const_mul (wave a s)
  have h2 := hF.integral_prod_right.const_mul ((a : ℂ) * I)
  have h3 := integral_integral_swap hF
  refine ⟨h1.sub h2, ?_⟩
  dsimp only [Function.uncurry, F, driftPrimitive] at h2 ⊢
  rw [integral_sub h1 h2, integral_const_mul (wave a s), integral_const_mul (↑a * I)]
  unfold F at h3
  simp only [integral_const_mul] at h3
  rw [h3]

end Quench
end
