module

public import Quench.Response.Slice

/-!
# The frequency integral

With the time integral taken first, the frequency description is absolutely
integrable both at the excitation threshold and at infinity. The proof includes
zero momentum, where positivity of the time primitive supplies an extra power of
the frequency at the threshold.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex

namespace Quench

def energyDensity (x κ w : ℝ) : ℝ := (w ^ 2 - κ ^ 2) ^ (x-1)

def resolventMass (x κ r w : ℝ) := energyDensity x κ w * w / (r ^ 2 + w ^ 2)

def sinePrimitive (w t : ℝ) := (1 - Real.cos (w*t)) / w

def modeEnergy (x κ t w : ℝ) := energyDensity x κ w * sinePrimitive w t

def energyPrimitive (x κ t : ℝ) : ℂ := ↑(∫ w in Ioi |κ|, modeEnergy x κ t w)

variable {x κ w t r : ℝ}

theorem aboveThreshold (hw : |κ| < w) : 0 < w ^ 2 - κ ^ 2 := by
  have hp := (abs_nonneg _).trans_lt hw
  nlinarith [sq_abs κ, mul_pos (sub_pos.mpr hw) (add_pos_of_pos_of_nonneg hp (abs_nonneg κ))]

theorem energyDensity_pos (x : ℝ) (hw : |κ| < w) : 0 < energyDensity x κ w :=
  Real.rpow_pos_of_pos (aboveThreshold hw) _

theorem resolventMass_integral (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (κ : ℝ) :
    ∫ w in Ioi |κ|, resolventMass x κ r w =
      Real.Gamma x * ((r^2+κ^2) ^ (x-1) * Real.Gamma (1-x)) / 2 := by
  let f := fun w : ℝ => w ^ 2 - κ ^ 2
  let g := fun y : ℝ => y ^ (x-1) / (r^2 + κ^2 + y)
  have him : f '' Ioi |κ| = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact aboveThreshold hw
    · intro hy
      have hp : 0 < y := hy
      have hq : 0 < y + κ^2 := by positivity
      have hs := Real.sq_sqrt hq.le
      exact ⟨Real.sqrt (y+κ^2), show |κ| < Real.sqrt (y+κ^2) by
        nlinarith [Real.sqrt_pos_of_pos hq, sq_abs κ], by unfold f; linarith⟩
  have hinj : InjOn f (Ioi |κ|) := by
    intro u hu v hv he
    have h₁ := (abs_nonneg _).trans_lt (show |κ| < u from hu)
    have h₂ := (abs_nonneg _).trans_lt (show |κ| < v from hv)
    unfold f at he
    exact (sq_eq_sq₀ h₁.le h₂.le).mp (by linarith)
  have hd (u : ℝ) (_ : u ∈ Ioi |κ|) : HasDerivWithinAt f (2*u) (Ioi |κ|) u := by
    simpa [f] using (((hasDerivAt_id' u).pow 2).sub_const (κ ^ 2)).hasDerivWithinAt
      (s := Ioi |κ|)
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g
  rw [him] at e
  rw [← stieltjes_power hx hx' (by positivity), e, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hp := (abs_nonneg _).trans_lt (show |κ| < u from hu)
  dsimp only [f, g, resolventMass, energyDensity, smul_eq_mul]
  rw [abs_of_pos (by positivity : 0 < 2*u),
    show r^2+κ^2+(u^2-κ^2) = r^2+u^2 by ring]
  ring

theorem resolventMass_integrable (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (κ : ℝ) :
    IntegrableOn (resolventMass x κ r) (Ioi |κ|) volume := by
  by_contra hn
  have e := resolventMass_integral hx hx' hr κ
  rw [integral_undef hn] at e
  have h1 := Real.Gamma_pos_of_pos hx
  have h2 := Real.Gamma_pos_of_pos (sub_pos.mpr hx')
  exact (ne_of_gt (by positivity : 0 <
    Real.Gamma x * ((r^2+κ^2) ^ (x-1) * Real.Gamma (1-x)) / 2)) e.symm

theorem sinePrimitive_eq (w t : ℝ) :
    sinePrimitive w t = ∫ u in (0:ℝ)..t, Real.sin (w*u) := by
  by_cases h : w = 0
  · simp [h, sinePrimitive]
  have e := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t) Real.sin w
  rw [smul_eq_mul, integral_sin, mul_zero, Real.cos_zero] at e
  rw [sinePrimitive, div_eq_iff h, mul_comm _ w, e]

theorem modeEnergy_nonneg (x t : ℝ) (hw : |κ| < w) : 0 ≤ modeEnergy x κ t w :=
  mul_nonneg (energyDensity_pos x hw).le
    (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) ((abs_nonneg _).trans hw.le))

theorem one_sub_cos_bound (u : ℝ) : 1 - Real.cos u ≤ u^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := u/2)) 2
  rw [sq_abs, sq_abs, Real.sin_sq_eq_half_sub, show 2*(u/2) = u by ring] at h
  nlinarith [sq_nonneg u]

theorem modeEnergy_bound (x : ℝ) (hw : |κ| < w) {B : ℝ} (ht : |t| ≤ B) :
    modeEnergy x κ t w ≤ (B^2+2) * resolventMass x κ 1 w := by
  have hp := (abs_nonneg _).trans_lt hw
  have hb : t^2 ≤ B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  unfold modeEnergy sinePrimitive resolventMass
  rw [one_pow, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hp (by positivity)]
  calc
    _ = energyDensity x κ w * ((1 - Real.cos (w*t)) * (1+w^2)) := by ring
    _ ≤ energyDensity x κ w * ((B^2+2)*w^2) := by
      apply mul_le_mul_of_nonneg_left _ (energyDensity_pos x hw).le
      nlinarith [one_sub_cos_bound (w*t), mul_le_mul_of_nonneg_left hb (sq_nonneg w),
        mul_le_mul_of_nonneg_right (Real.neg_one_le_cos (w*t)) (sq_nonneg w)]
    _ = _ := by ring

theorem modeEnergy_measurable (x κ : ℝ) :
    Measurable (Function.uncurry (modeEnergy x κ)) := by
  unfold Function.uncurry modeEnergy energyDensity sinePrimitive
  fun_prop

theorem modeEnergy_integrable (hx : 0 < x) (hx' : x < 1) (κ t : ℝ) :
    IntegrableOn (modeEnergy x κ t) (Ioi |κ|) volume := by
  refine (Integrable.const_mul (resolventMass_integrable hx hx' one_pos κ) (|t|^2+2)).mono'
    (by unfold modeEnergy energyDensity sinePrimitive; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  rw [Real.norm_of_nonneg (modeEnergy_nonneg x t hw)]
  exact modeEnergy_bound x hw le_rfl

theorem energyPrimitive_continuous (hx : 0 < x) (hx' : x < 1) (κ : ℝ) :
    Continuous (energyPrimitive x κ) := by
  apply continuous_ofReal.comp
  apply continuous_iff_continuousAt.mpr
  intro s
  refine continuousAt_of_dominated (F := modeEnergy x κ) ?_ ?_
    (Integrable.const_mul (resolventMass_integrable hx hx' one_pos κ) ((|s|+1)^2+2)) ?_
  · exact .of_forall fun t => (modeEnergy_integrable hx hx' κ t).aestronglyMeasurable
  · have h : ∀ᶠ t in 𝓝 s, |t| < |s|+1 :=
      (continuous_abs.tendsto _).eventually (gt_mem_nhds (by linarith : |s| < |s|+1))
    filter_upwards [h] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [Real.norm_of_nonneg (modeEnergy_nonneg x t hw)]
    exact modeEnergy_bound x hw ht.le
  · refine ae_of_all _ fun w => ?_
    unfold modeEnergy sinePrimitive
    fun_prop

theorem decay_cos_integrable (hr : 0 < r) (w : ℝ) :
    IntegrableOn (fun t => decay r t * Real.cos (w*t)) (Ioi 0) volume := by
  apply (Integrable.norm (decay_integrable hr 0)).mono' (by unfold decay; fun_prop)
  refine ae_of_all _ fun t => ?_
  rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

theorem decay_cos_integral (hr : 0 < r) (w : ℝ) :
    ∫ t in Ioi (0:ℝ), decay r t * Real.cos (w*t) = r / (r^2+w^2) := by
  let a := -(r : ℂ) + w * I
  have ha : a.re < 0 := by simp [a, hr]
  have e : (fun t => decay r t * Real.cos (w*t)) =
      (fun t : ℝ => RCLike.re (exp (a * t))) := by
    ext1 t
    change _ = (exp (a * ↑t)).re
    rw [Complex.exp_re]
    simp [a, decay, mul_comm]
  rw [e, integral_re (integrableOn_exp_mul_complex_Ioi ha 0),
    integral_exp_mul_complex_Ioi ha]
  change (-exp (a * ↑(0:ℝ)) / a).re = _
  simp [div_re, normSq_apply, a, sq]

theorem decay_modeEnergy_integrable (hr : 0 < r) (x κ w : ℝ) :
    IntegrableOn (fun t => decay r t * modeEnergy x κ t w) (Ioi 0) volume := by
  have hi := ((Integrable.sub (decay_integrable hr 0)
    (decay_cos_integrable hr w)).div_const w).const_mul (energyDensity x κ w)
  refine hi.congr (ae_of_all _ fun t => ?_)
  simp only [modeEnergy, sinePrimitive, Pi.sub_apply]
  ring

theorem decay_modeEnergy_integral (hr : 0 < r) {w : ℝ} (hw : 0 < w) (x κ : ℝ) :
    ∫ t in Ioi (0:ℝ), decay r t * modeEnergy x κ t w = resolventMass x κ r w / r := by
  have e : (fun t => decay r t * modeEnergy x κ t w) = (fun t =>
      energyDensity x κ w * ((decay r t - decay r t * Real.cos (w*t)) / w)) := by
    ext1 t
    unfold modeEnergy sinePrimitive
    ring
  rw [e, integral_const_mul, integral_div, integral_sub (decay_integrable hr 0)
    (decay_cos_integrable hr w), decay_integral hr, decay_cos_integral hr,
    show decay r 0 = 1 by simp [decay], resolventMass]
  have h : 0 < r^2 + w^2 := by positivity
  field_simp
  ring

theorem decay_modeEnergy_prod (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (κ : ℝ) :
    Integrable (Function.uncurry fun t w => decay r t * modeEnergy x κ t w)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi |κ|))) := by
  have hm : Measurable (Function.uncurry fun t w => decay r t * modeEnergy x κ t w) :=
    (show Measurable (fun p : ℝ × ℝ => decay r p.1) by unfold decay; fun_prop).mul
      (modeEnergy_measurable x κ)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun w => decay_modeEnergy_integrable hr x κ w, ?_⟩
  refine (Integrable.div_const (resolventMass_integrable hx hx' hr κ) r).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  rw [← decay_modeEnergy_integral hr ((abs_nonneg _).trans_lt hw) x κ]
  exact integral_congr_ae (ae_of_all _ fun t =>
    (Real.norm_of_nonneg (mul_nonneg (decay_pos _ _).le (modeEnergy_nonneg x t hw))).symm)

theorem energyPrimitive_order (hx : 0 < x) (hx' : x < 1) (κ : ℝ) :
    ExponentialOrder (energyPrimitive x κ) := by
  intro r hr
  have h := (decay_modeEnergy_prod hx hx' hr κ).integral_prod_left
  apply Integrable.congr (Integrable.ofReal (𝕜 := ℂ) h)
  refine ae_of_all _ fun t => ?_
  change ↑(∫ w in Ioi |κ|, decay r t * modeEnergy x κ t w) = (decay r t : ℂ) * energyPrimitive x κ t
  rw [integral_const_mul, ofReal_mul, energyPrimitive]

theorem energyPrimitive_laplace (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (κ : ℝ) :
    timeLaplace (energyPrimitive x κ) r =
      ↑(Real.Gamma x * ((r^2+κ^2) ^ (x-1) * Real.Gamma (1-x)) / 2 / r : ℝ) := by
  have h := integral_integral_swap (decay_modeEnergy_prod hx hx' hr κ)
  let f := fun w => ∫ t in Ioi (0:ℝ), decay r t * modeEnergy x κ t w
  have he : ∫ w in Ioi |κ|, f w = ∫ w in Ioi |κ|, resolventMass x κ r w / r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro w hw
    exact decay_modeEnergy_integral hr ((abs_nonneg _).trans_lt hw) x κ
  rw [timeLaplace, ← resolventMass_integral hx hx' hr, ← integral_div, ← he]
  unfold f
  rw [← h, ← integral_complex_ofReal]
  simp only [integral_const_mul, ofReal_mul, energyPrimitive]

def stationaryEnergy (x κ t : ℝ) := (↑(2 * spectralAmplitude x) : ℂ) * energyPrimitive x κ t

/-- The spectral result at zero drift follows by identifying two Laplace transforms.
No limit at the threshold or convention about the order of the time and frequency
integrals is implicit in the formula. -/
theorem stationary_energy (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (ht : 0 < t) :
    primitive (spatialRate x κ) t = stationaryEnergy x κ t := by
  have hm := spatialRate_measurable x κ
  have hi := spatialRate_order hx' κ
  have hj : ExponentialOrder (stationaryEnergy x κ) := by
    intro r hr
    refine (Integrable.const_mul (energyPrimitive_order hx hx' κ r hr)
      (↑(2 * spectralAmplitude x) : ℂ)).congr (ae_of_all _ fun t => ?_)
    exact mul_left_comm _ _ _
  refine timeLaplace_ext (g := stationaryEnergy x κ) (hi.primitive_continuous hm)
    (continuous_const.mul (energyPrimitive_continuous hx hx' κ)).continuousOn
    (hi.primitiveOrder hm) hj ?_ (show t ∈ Ioi 0 from ht)
  intro r hr
  have he : timeLaplace (stationaryEnergy x κ) r =
      (↑(2 * spectralAmplitude x) : ℂ) * timeLaplace (energyPrimitive x κ) r := by
    unfold timeLaplace stationaryEnergy
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
  rw [(primitive_decay hm hr (hi r hr)).2, spatialRate_laplace hx hx' hr, he,
    energyPrimitive_laplace hx hx' hr]
  push_cast
  ring

end Quench
end
