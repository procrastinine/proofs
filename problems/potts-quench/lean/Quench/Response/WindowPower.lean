module

public import Quench.Response.SpectralEquivalence

/-!
# Sharp endpoints for the continuum spectrum

A smooth spatial window makes a sharp time interval integrable throughout
the range 0 < x < 1. This includes a moving frame at the speed of the cone.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Quench

theorem windowWeight_positive : PositiveWeight windowWeight := by
  unfold windowWeight
  exact ⟨((show Continuous (fun q : Lab => 1 + |q.2|) by fun_prop).inv₀
    (fun q => by positivity)).mul spaceWeight_labWeight.continuous,fun q =>
      mul_pos (by positivity) (spaceWeight_labWeight.pos q)⟩

theorem integrable_softWeight : Integrable softWeight volume := by
  refine (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 2) (by simp)).congr ?_
  refine ae_of_all _ fun x => ?_
  simp only [Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + |x|), Real.rpow_two,
    softWeight, inv_pow]

variable {x γ : ℝ}

theorem nullPower_pos (x : ℝ) : ∀ᵐ a ∂nullPower x, 0 < a :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem power_quadrant (x : ℝ) :
    ∀ᵐ p ∂(nullPower x).prod (nullPower x), 0 < p.1 ∧ 0 < p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (nullPower_pos x)).and
    (Measure.quasiMeasurePreserving_snd.ae (nullPower_pos x))

theorem integrable_stieltjes (hx : 0 < x) (hx' : x < 1) :
    IntegrableOn (fun b : ℝ => b^(x-1) / (1+b)) (Ioi 0) volume := by
  by_contra hn
  have hi := stieltjes_power hx hx' one_pos
  rw [integral_undef hn,Real.one_rpow, one_mul] at hi
  exact (mul_pos (Real.Gamma_pos_of_pos hx) (Real.Gamma_pos_of_pos (sub_pos.mpr hx'))).ne hi

theorem nullPower_linear (hx : 0 < x) (hx' : x < 1) :
    Integrable (fun a : ℝ => (1+|a|)⁻¹) (nullPower x) := by
  rw [nullPower, integrable_withDensity_iff_integrable_smul' (powerDensity_measurable x)
    (ae_of_all _ (powerDensity_finite x))]
  refine ((integrable_stieltjes hx hx').div_const (Real.Gamma x)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  rw [powerDensity_real hx (show 0 < a from ha),abs_of_pos (show 0 < a from ha),smul_eq_mul]
  ring

theorem nullPower_translated (hx : 0 < x) (hx' : x < 1) :
    ∃ C : ℝ, ∀ a : ℝ, Integrable (fun b => softWeight (a-b)) (nullPower x) ∧
      (∫ b, softWeight (a-b) ∂nullPower x) ≤ C := by
  let F (b : ℝ) := b^(x-1) / (1+b)
  have hg := Real.Gamma_pos_of_pos hx
  refine ⟨((∫ b in Ioi (0:ℝ), F b) + ∫ b, softWeight b) / Real.Gamma x,fun a => ?_⟩
  let G (b : ℝ) := (powerDensity x b).toReal • softWeight (a-b)
  have gi : IntegrableOn (fun b => softWeight (a-b)) (Ioi 0) volume :=
    (integrable_softWeight.comp_sub_left a).integrableOn
  have hi : IntegrableOn F (Ioi 0) volume := integrable_stieltjes hx hx'
  have hm := (hi.add gi).div_const (Real.Gamma x)
  have hb : ∀ᵐ b ∂volume.restrict (Ioi 0),
      ‖G b‖ ≤ (F b + softWeight (a-b)) / Real.Gamma x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    have h : 0 < b := hb
    have hc := softWeight_pos (a-b)
    have hd := Real.rpow_pos_of_pos h (x-1)
    have hh : b^(x-1) ≤ F b + 1 := by
      have hu : b^x ≤ 1 + b := by
        rcases le_total b 1 with h'|h'
        · exact (Real.rpow_le_one h.le h' hx.le).trans (by linarith)
        · exact (Real.rpow_le_rpow_of_exponent_le h' hx'.le).trans (by rw [Real.rpow_one];linarith)
      rw [show x = (x-1)+1 by ring,Real.rpow_add h,Real.rpow_one] at hu
      unfold F
      field_simp
      linarith
    rw [show G b = b^(x-1) / Real.Gamma x * softWeight (a-b) from by
      simp [G,powerDensity_real hx h],Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hh hc.le).trans ?_) hg.le
    rw [add_mul,one_mul]
    exact add_le_add_left (mul_le_of_le_one_right
      (show 0 ≤ F b by unfold F;positivity) (softWeight_le_one _)) _
  have hl : IntegrableOn G (Ioi 0) volume := hm.mono' (by apply Measurable.aestronglyMeasurable; unfold G softWeight powerDensity; fun_prop) hb
  rw [nullPower,integrable_withDensity_iff_integrable_smul' (powerDensity_measurable x)
    (ae_of_all _ (powerDensity_finite x)),integral_withDensity_eq_integral_toReal_smul
      (powerDensity_measurable x) (ae_of_all _ (powerDensity_finite x))]
  refine ⟨hl, (integral_mono_ae hl hm (hb.mono fun _ h => (le_abs_self _).trans h)).trans ?_⟩
  simp only [Pi.add_apply,integral_div,integral_add hi gi]
  apply div_le_div_of_nonneg_right _ hg.le
  apply add_le_add le_rfl
  rw [← integral_sub_left_eq_self softWeight volume a]
  exact setIntegral_le_integral (integrable_softWeight.comp_sub_left a)
    (ae_of_all _ fun _ => (softWeight_pos _).le)

theorem nullPower_window (hx : 0 < x) (hx' : x < 1) :
    Integrable (fun p : Lab => (1+|p.1|)⁻¹ * softWeight (p.1-p.2))
      ((nullPower x).prod (nullPower x)) := by
  obtain ⟨C,hC⟩ := nullPower_translated hx hx'
  have hc : Continuous (fun p : Lab => (1+|p.1|)⁻¹ * softWeight (p.1-p.2)) :=
    ((show Continuous (fun p : Lab => 1+|p.1|) by fun_prop).inv₀ fun _ => by positivity).mul
      (softWeight_continuous.comp (continuous_fst.sub continuous_snd))
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun a => ((hC a).1.const_mul ((1+|a|)⁻¹)),
    ((nullPower_linear hx hx').mul_const C).mono'
      (hc.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_⟩
  refine ae_of_all _ fun a => ?_
  simp only [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (1+|a|)⁻¹),
    Real.norm_of_nonneg (softWeight_pos _).le,integral_const_mul]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => (softWeight_pos _).le)]
  exact mul_le_mul_of_nonneg_left (hC a).2 (by positivity)

theorem laboratory_min (hγ : |γ| ≤ 1) (p : Cone) :
    min (p.1 : ℝ) p.2 ≤ (laboratory γ p).2 := by
  have h := mul_le_mul_of_nonneg_right hγ (abs_nonneg (momentum p))
  rw [← abs_mul,one_mul] at h
  have hl := (abs_le.mp h).1
  simp only [laboratory,momentum] at *
  rcases le_total (p.1 : ℝ) (p.2 : ℝ) with h'|h'
  · rw [min_eq_left h']
    rw [abs_of_nonpos (sub_nonpos.mpr h')] at hl
    linarith [p.1.coe_nonneg]
  · rw [min_eq_right h']
    rw [abs_of_nonneg (sub_nonneg.mpr h')] at hl
    linarith [p.2.coe_nonneg]

theorem continuum_positive_energy (hγ : |γ| ≤ 1) (x A : ℝ) :
    ∀ᵐ q ∂continuum γ x A, 0 < q.2 := by
  rw [continuum,ae_map_iff (laboratory_continuous _).aemeasurable
    (measurableSet_lt measurable_const measurable_snd)]
  apply Measure.ae_smul_measure
  rw [powerSpectrum,ae_map_iff toCone_measurable.aemeasurable
    (measurableSet_lt measurable_const (laboratory_continuous γ).snd.measurable)]
  filter_upwards [power_quadrant x] with p hp
  refine lt_of_lt_of_le ?_ (laboratory_min hγ (toCone p))
  simp only [toCone,Real.coe_toNNReal _ hp.1.le,Real.coe_toNNReal _ hp.2.le]
  exact lt_min hp.1 hp.2

theorem continuum_window (hγ : |γ| ≤ 1) (hx : 0 < x) (hx' : x < 1) (A : ℝ) :
    Integrable windowWeight (continuum γ x A) := by
  have hc := windowWeight_positive.continuous
  rw [continuum, integrable_map_measure hc.aestronglyMeasurable
    (laboratory_continuous _).aemeasurable]
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [powerSpectrum,integrable_map_measure
    (hc.comp (laboratory_continuous _)).aestronglyMeasurable toCone_measurable.aemeasurable]
  have h := nullPower_window hx hx'
  refine (h.add (integrable_swap_iff.mpr h)).mono' ((hc.comp
    (laboratory_continuous _)).measurable.comp toCone_measurable).aestronglyMeasurable ?_
  filter_upwards [power_quadrant x] with p hp
  simp only [Function.comp_apply,Pi.add_apply, Prod.swap,windowWeight,spaceWeight]
  rw [show softWeight (p.2-p.1) = softWeight (p.1-p.2) by rw [softWeight,softWeight,abs_sub_comm],
    ← add_mul,show (laboratory γ (toCone p)).1 = p.1-p.2 by simp only
      [laboratory,momentum,toCone,Real.coe_toNNReal _ hp.1.le,Real.coe_toNNReal _ hp.2.le]]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (softWeight_pos _).le)]
  apply mul_le_mul_of_nonneg_right _ (softWeight_pos _).le
  have he := (laboratory_min hγ (toCone p)).trans (le_abs_self _)
  simp only [toCone,Real.coe_toNNReal _ hp.1.le,Real.coe_toNNReal _ hp.2.le] at he
  rw [← abs_of_pos hp.1,← abs_of_pos hp.2] at he
  replace he : min |p.1| |p.2| ≤ |(laboratory γ (toCone p)).2| := by
    simpa only [abs_of_pos hp.1,abs_of_pos hp.2,toCone] using he
  rcases min_le_iff.mp he with h'|h'
  · exact (inv_anti₀ (by positivity : 0 < 1+|p.1|) (add_le_add le_rfl h')).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (inv_anti₀ (by positivity : 0 < 1+|p.2|) (add_le_add le_rfl h')).trans
      (le_add_of_nonneg_left (by positivity))

end Quench
end
