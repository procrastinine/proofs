module

public import Mbl.Transport.Current
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A probability law for the rotation angle

The two-sided exponential density has a bounded distortion under
translation by at most one. Its Fourier transform is the resolvent
kernel 1/(1+x²), which can detect small transfers at any radius.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.ScaleDecay

open Real MeasureTheory Filter
open scoped ENNReal

/-- Angle distribution used to average the frequency tests. -/
def angle : Measure ℝ := volume.withDensity (fun a => ENNReal.ofReal (exp (-|a|)/2))

/-- Mean weight of frequencies within 1/T of zero. -/
def low (μ : ℝ → Measure ℝ) (T : ℝ) := ∫ a, (μ a).real {x | |x| ≤ 1/T} ∂angle

private def density (a : ℝ) := exp (-|a|)/2

private theorem density_pos (a : ℝ) : 0 < density a := by unfold density; positivity

private theorem integrable_density : Integrable density := by
  have h : Integrable (fun a : ℝ => exp (-|a|)) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
    refine ⟨(integrableOn_exp_Iic 0).congr_fun ?_ measurableSet_Iic,
      (integrableOn_exp_neg_Ioi 0).congr_fun ?_ measurableSet_Ioi⟩
    · intro a ha
      dsimp only
      rw [abs_of_nonpos (Set.mem_Iic.mp ha), neg_neg]
    · intro a ha
      dsimp only
      rw [abs_of_pos (Set.mem_Ioi.mp ha)]
  exact h.div_const _

private theorem integral_even {f : ℝ → ℝ} (hi : Integrable (fun a => density a * f a))
    (he : ∀ a, f (-a) = f a) :
    (∫ a, density a * f a) = ∫ a in Set.Ioi (0:ℝ), exp (-a) * f a := by
  have hp : (∫ a in Set.Ioi (0:ℝ), density a * f a) =
      (∫ a in Set.Ioi (0:ℝ), exp (-a) * f a) / 2 := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi (fun a ha => ?_)
    rw [density, abs_of_pos (Set.mem_Ioi.mp ha)]
    ring
  have hn := integral_comp_neg_Ioi 0 (fun a => density a * f a)
  have he' (a : ℝ) : density (-a) = density a := by simp [density]
  simp only [neg_zero, he, he'] at hn
  rw [← integral_add_compl (s := Set.Ioi 0) measurableSet_Ioi hi, Set.compl_Ioi, ← hn, hp]
  ring

instance angle_probability : IsProbabilityMeasure angle := by
  have hi : Integrable (fun a => density a * 1) := by simpa using integrable_density
  have h := integral_even (f := fun _ => 1) hi (fun _ => rfl)
  simp only [mul_one, integral_exp_neg_Ioi_zero] at h
  rw [isProbabilityMeasure_iff, angle, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ a, ENNReal.ofReal (density a)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_density
    (Eventually.of_forall fun a => (density_pos a).le), h, ENNReal.ofReal_one]

private theorem integrable_angle {f : ℝ → ℝ} :
    Integrable f angle ↔ Integrable (fun a => density a * f a) := by
  rw [angle, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he (a : ℝ) : (ENNReal.ofReal (exp (-|a|)/2)).toReal = density a :=
    ENNReal.toReal_ofReal (density_pos _).le
  simp only [smul_eq_mul, he]

private theorem integral_angle (f : ℝ → ℝ) :
    (∫ a, f a ∂angle) = ∫ a, density a * f a := by
  rw [angle, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  change (ENNReal.ofReal (density a)).toReal • f a = density a * f a
  rw [smul_eq_mul, ENNReal.toReal_ofReal (density_pos a).le]

theorem angle_even {f : ℝ → ℝ} (hf : Integrable f angle) (he : ∀ a, f (-a) = f a) :
    (∫ a, f a ∂angle) = ∫ a in Set.Ioi (0:ℝ), exp (-a) * f a :=
  (integral_angle f).trans (integral_even (integrable_angle.mp hf) he)

private theorem shift_density (a : ℝ) {h : ℝ} (hh : |h| ≤ 1) :
    density a ≤ 3*density (a+h) := by
  have he : -|a| ≤ 1 + -|a+h| := by linarith [abs_add_le a h]
  have hl := exp_le_exp.mpr he
  rw [exp_add] at hl
  unfold density
  linarith [mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos (-|a+h|)).le]

theorem integrable_shift {f : ℝ → ℝ} (hf : Integrable f angle) {h : ℝ} (hh : |h| ≤ 1) :
    Integrable (fun a => f (a+h)) angle := by
  rw [integrable_angle] at hf ⊢
  let g (a : ℝ) := density a / density (a+h)
  have hg : Continuous g := by
    unfold g
    exact Continuous.div₀ (by unfold density; fun_prop) (by unfold density; fun_prop)
      (fun a => (density_pos _).ne')
  have hb (a : ℝ) : ‖g a‖ ≤ 3 := by
    have hg₀ : 0 ≤ g a := div_nonneg (density_pos _).le (density_pos _).le
    rw [norm_of_nonneg hg₀]
    exact (div_le_iff₀ (density_pos _)).mpr (shift_density a hh)
  refine ((hf.comp_add_right h).bdd_mul hg.aestronglyMeasurable
    (Eventually.of_forall hb)).congr (Eventually.of_forall fun a => ?_)
  dsimp only [g]
  rw [← mul_assoc, div_mul_cancel₀ _ (density_pos _).ne']

/-- Translating the angle by at most one costs a factor at most three
for every nonnegative integrable quantity. -/
theorem angle_shift_le {f : ℝ → ℝ} (hf : Integrable f angle) (hp : ∀ a, 0 ≤ f a)
    {h : ℝ} (hh : |h| ≤ 1) :
    (∫ a, f (a+h) ∂angle) ≤ 3*(∫ a, f a ∂angle) := by
  rw [integral_angle, integral_angle]
  have hi := (integrable_angle.mp hf).comp_add_right h
  refine (integral_mono (integrable_angle.mp (integrable_shift hf hh))
    (hi.const_mul 3) (fun a => ?_)).trans_eq ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (shift_density _ hh) (hp _)
  · rw [integral_const_mul, integral_add_right_eq_self (fun a => density a * f a) h]

/-- The two tails of the angle law have total mass exp(-u). -/
theorem angle_tail {u : ℝ} (hu : 0 ≤ u) : angle.real {a | u < |a|} = exp (-u) := by
  have hm : MeasurableSet {a : ℝ | u < |a|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hi : Integrable ({a : ℝ | u < |a|}.indicator (1 : ℝ → ℝ)) angle :=
    (integrable_const (1:ℝ)).indicator hm
  rw [← integral_indicator_one hm, angle_even hi (by intro a; simp [Set.indicator, abs_neg])]
  have he : ∀ a ∈ Set.Ioi (0:ℝ), exp (-a) * {t : ℝ | u < |t|}.indicator (1 : ℝ → ℝ) a =
      (Set.Ioi u).indicator (fun a => exp (-a)) a := by
    intro a ha
    simp [Set.indicator, abs_of_pos (Set.mem_Ioi.mp ha)]
  rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Ioi,
    Set.Ioi_inter_Ioi, max_eq_right hu, integral_exp_neg_Ioi]

variable {μ : ℝ → Measure ℝ} [∀ a, IsProbabilityMeasure (μ a)]

theorem integrable_low (hm : Measurable μ) (T : ℝ) :
    Integrable (fun a => (μ a).real {x | |x| ≤ 1/T}) angle := by
  have he : MeasurableSet {x : ℝ | |x| ≤ 1/T} :=
    measurableSet_le continuous_abs.measurable measurable_const
  refine Integrable.of_bound (((Measure.measurable_coe he).comp hm).ennreal_toReal.aestronglyMeasurable)
    1 (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem low_bounds (hm : Measurable μ) (T : ℝ) : low μ T ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => measureReal_nonneg), le_trans ?_ (by
    rw [integral_const, probReal_univ, one_smul] : (∫ _a, (1:ℝ) ∂angle) ≤ 1)⟩
  exact integral_mono (integrable_low hm T) (integrable_const (1:ℝ)) fun _ =>
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem low_antitone (hm : Measurable μ) : AntitoneOn (low μ) (Set.Ici 1) := by
  intro s hs t _ hst
  exact integral_mono (integrable_low hm t) (integrable_low hm s) fun a =>
    measureReal_mono (fun _ hx => le_trans hx (one_div_le_one_div_of_le
      (zero_lt_one.trans_le hs) hst))

end Mbl.Counting.ScaleDecay
