module

public import Quench.Response.Drift

/-!
# Equivalent energy representation of the quench curve

The formula as an integral in energy follows from the one in space for every mode.
The time integral is taken first. This gives an absolutely convergent outer integral
without any damping factor, even at zero momentum.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex

namespace Quench

def spectralMode (x κ a s w : ℝ) : ℂ :=
  energyDensity x κ w * ∫ t in (0:ℝ)..s, wave a t * ↑(Real.sin (w*t))

def energyCurve (x γ κ s : ℝ) : ℂ :=
  ↑(2 * spectralAmplitude x) * ∫ w in Ioi |κ|, spectralMode x κ (-κ*γ) s w

variable {x κ s : ℝ}

theorem modeEnergy_interval (hx : 0 < x) (hx' : x < 1) (κ s : ℝ) :
    Integrable (Function.uncurry (modeEnergy x κ))
      ((volume.restrict (Ioo 0 s)).prod (volume.restrict (Ioi |κ|))) := by
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo 0 s) volume :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hj := Integrable.const_mul (resolventMass_integrable hx hx' one_pos κ) (s^2+2)
  refine (Integrable.mul_prod hi hj).mono' (modeEnergy_measurable x κ).aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with p hp
  simp only [one_mul, Function.uncurry, Real.norm_of_nonneg (modeEnergy_nonneg x _ hp.2)]
  exact modeEnergy_bound x hp.2 (by rw [abs_of_pos hp.1.1]; exact hp.1.2.le)

theorem spectralMode_eq_drift (x κ a w : ℝ) (hs : 0 ≤ s) :
    spectralMode x κ a s w = driftPrimitive a (fun t => (modeEnergy x κ t w : ℂ)) s := by
  let f := fun t : ℝ => (↑(Real.sin (w*t)) : ℂ)
  have h : (fun t => (modeEnergy x κ t w : ℂ)) =
      (fun t => (energyDensity x κ w : ℂ) * primitive f t) := by
    ext1 t
    simp only [modeEnergy, sinePrimitive_eq, primitive, f, intervalIntegral.integral_ofReal,
      ofReal_mul]
  have hc : Continuous f := by unfold f; fun_prop
  rw [h, driftPrimitive_const_mul, primitive_drift hs
    (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  rfl

theorem spectralMode_neg_time (x κ a s w : ℝ) :
    spectralMode x κ a (-s) w = spectralMode x κ (-a) s w := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := s)
    (fun t => wave a t * (↑(Real.sin (w*t)) : ℂ))
  rw [neg_zero, intervalIntegral.integral_symm 0 (-s)] at h
  simp only [wave, mul_neg, neg_mul, Real.sin_neg, ofReal_neg, intervalIntegral.integral_neg,
    neg_inj] at h
  unfold spectralMode wave
  simp only [neg_mul, ofReal_neg]
  rw [h]

theorem spectralMode_zero (x κ a : ℝ) : spectralMode x κ a 0 = 0 := by
  ext1 w
  simp [spectralMode]

theorem spectralMode_pos_time (hx : 0 < x) (hx' : x < 1) (κ a : ℝ) (hs : 0 ≤ s) :
    IntegrableOn (spectralMode x κ a s) (Ioi |κ|) volume ∧
    driftPrimitive a (energyPrimitive x κ) s =
      ∫ w in Ioi |κ|, spectralMode x κ a s w := by
  let H := fun t w => (modeEnergy x κ t w : ℂ)
  have hi : IntegrableOn (H s) (Ioi |κ|) volume := Integrable.ofReal (modeEnergy_integrable hx hx' κ s)
  have hj : Integrable (Function.uncurry H)
      ((volume.restrict (Ioo 0 s)).prod (volume.restrict (Ioi |κ|))) :=
    Integrable.ofReal (modeEnergy_interval hx hx' κ s)
  have h := driftPrimitive_integral hi hj a
  have e : spectralMode x κ a s = fun w => driftPrimitive a (fun t => H t w) s :=
    funext fun w => spectralMode_eq_drift x κ a w hs
  have e' : energyPrimitive x κ = fun t => ∫ w in Ioi |κ|, H t w := by
    ext1 t
    rw [energyPrimitive]
    unfold H
    rw [integral_complex_ofReal]
  rw [e, e']
  exact h

theorem spectralMode_integrable (hx : 0 < x) (hx' : x < 1) (κ a s : ℝ) :
    IntegrableOn (spectralMode x κ a s) (Ioi |κ|) volume := by
  rcases le_total 0 s with hs | hs
  · exact (spectralMode_pos_time hx hx' κ a hs).1
  · have e : spectralMode x κ a s = spectralMode x κ (-a) (-s) := by
      ext1 w
      rw [spectralMode_neg_time, neg_neg]
    rw [e]
    exact (spectralMode_pos_time hx hx' _ _ (neg_nonneg.mpr hs)).1

theorem curve_neg_time (x γ κ s : ℝ) : curve x γ κ (-s) = curve x (-γ) κ s := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := s)
    (fun T => ∫ X : ℝ, planeWave γ κ (T,X) * (commutator x X T : ℂ))
  rw [neg_zero, intervalIntegral.integral_symm 0 (-s)] at h
  simp only [planeWave, commutator_neg_time, ofReal_neg, mul_neg, integral_neg,
    intervalIntegral.integral_neg, neg_inj] at h
  simp only [curve, planeWave, neg_mul]
  exact h.symm

theorem energyCurve_neg_time (x γ κ s : ℝ) :
    energyCurve x γ κ (-s) = energyCurve x (-γ) κ s := by
  simp only [energyCurve, spectralMode_neg_time, mul_neg]

theorem curve_eq_drift (hx' : x < 1) (γ κ : ℝ) (hs : 0 ≤ s) :
    curve x γ κ s = driftPrimitive (-κ*γ) (primitive (spatialRate x κ)) s := by
  rw [primitive_drift hs ((spatialRate_order hx' κ).integrableOn (spatialRate_measurable x κ))]
  unfold curve
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [spatialRate]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun X => ?_
  have e : planeWave γ κ (t,X) = wave (-κ*γ) t * wave (-κ) X := by
    rw [planeWave, wave_add, mul_comm]
    congr 1
    unfold wave
    rw [mul_assoc]
  simp only [e, mul_assoc]

theorem curve_eq_energy_pos (hx : 0 < x) (hx' : x < 1) (γ κ : ℝ) (hs : 0 < s) :
    curve x γ κ s = energyCurve x γ κ s := by
  have he : EqOn (primitive (spatialRate x κ)) (stationaryEnergy x κ) (Ioi 0) :=
    fun _ ht => stationary_energy hx hx' κ ht
  rw [curve_eq_drift hx' γ κ hs.le, driftPrimitive_congr hs he]
  unfold stationaryEnergy
  rw [driftPrimitive_const_mul, (spectralMode_pos_time hx hx' κ _ hs.le).2]
  rfl

/-- Real space and energy give the same curve for arbitrary signed time, momentum
and drift velocity. -/
theorem curve_eq_energy (hx : 0 < x) (hx' : x < 1) (γ κ s : ℝ) :
    curve x γ κ s = energyCurve x γ κ s := by
  rcases lt_trichotomy 0 s with hs | hs | hs
  · exact curve_eq_energy_pos hx hx' γ κ hs
  · subst s
    simp [curve, energyCurve, spectralMode_zero]
  · simpa only [curve_neg_time, energyCurve_neg_time, neg_neg] using
      curve_eq_energy_pos hx hx' (-γ) κ (neg_pos.mpr hs)

theorem spectral_quench {μ : Measure Cone} (hμ : Integrable weight μ) (hf : Spacelike μ)
    {c a d A R : ℝ} (hx : 0 < x) (hx' : x < 1) (hc : 0 < c) (ha : 0 < a)
    (hd : 0 < d) (hA : 0 ≤ A)
    (hm : ∀ k : ℕ, autocorrelation μ c (a + k * d) = A * (a + k * d) ^ (-2*x))
    (hR : 0 < R) :
    TendstoUniformlyOn (modeLoss μ R)
      (fun m => A * energyCurve x m.drift m.momentum m.time) (𝓝[>] 0) {m | |m.time| ≤ R} := by
  simpa only [curve_eq_energy hx hx'] using quench_curve hμ hf hx hx' hc ha hd hA hm hR

end Quench
end
