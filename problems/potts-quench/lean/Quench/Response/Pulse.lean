module

public import Quench.Response.Uniform

/-!
# Momentum-dependent quench

A single detector bound gives a uniform result for all momenta and drift velocities
on each bounded interval of signed times. We use the spatial coordinate X in the
moving frame. A laboratory plane wave therefore has phase -κ (X + γ T).
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped NNReal ENNReal

namespace Quench

structure Mode where
  drift : ℝ
  momentum : ℝ
  time : ℝ

def planeWave (γ κ : ℝ) (p : ℝ × ℝ) := wave (-κ) (p.2 + γ * p.1)

def rectangle (R s : ℝ) := Ioo (min 0 s) (max 0 s) ×ˢ Ioo (-R) R

def pulse (R : ℝ) (m : Mode) := (rectangle R m.time).indicator (planeWave m.drift m.momentum)

def modeIntegral (R : ℝ) (g : ℝ × ℝ → ℝ) (m : Mode) :=
  ∫ T in (0 : ℝ)..m.time, ∫ X in Ioo (-R) R, planeWave m.drift m.momentum (T, X) * (g (T,X) : ℂ)

/-- Loss in the regularized correlation, with a spatial window in the moving frame. -/
def modeLoss (μ : Measure Cone) (R σ : ℝ) : Mode → ℂ :=
  modeIntegral R (fun p => response μ σ p.2 p.1)

/-- The limiting spatial integral is supported in the forward and backward cones. -/
def curve (x γ κ s : ℝ) : ℂ :=
  ∫ T in (0 : ℝ)..s, ∫ X : ℝ, planeWave γ κ (T, X) * (commutator x X T : ℂ)

variable {μ : Measure Cone} {x A R s : ℝ} {m : Mode}

theorem planeWave_measurable (γ κ : ℝ) : Measurable (planeWave γ κ) := by
  unfold planeWave wave
  fun_prop

theorem norm_planeWave (γ κ : ℝ) (p : ℝ × ℝ) : ‖planeWave γ κ p‖ = 1 := norm_wave _ _

theorem rectangle_measurable (R s : ℝ) : MeasurableSet (rectangle R s) :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem rectangle_subset (h : |s| ≤ R) : rectangle R s ⊆ window R := by
  have hp := (abs_nonneg s).trans h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  exact Set.prod_mono (Ioo_subset_Ioo (le_min (neg_nonpos.mpr hp) h₁) (max_le hp h₂))
    (Subset.refl _)

theorem pulse_mem (R : ℝ) (m : Mode) : pulse R m ∈ detectors := by
  refine ⟨(planeWave_measurable _ _).indicator (rectangle_measurable _ _), fun p => ?_⟩
  by_cases h : p ∈ rectangle R m.time
  · simp only [pulse, indicator_of_mem h, norm_planeWave, le_refl]
  · simp [pulse, h]

theorem modeIntegral_eq {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g (window R) volume)
    (ht : |m.time| ≤ R) :
    modeIntegral R g m =
      if 0 ≤ m.time then detected R g (pulse R m) else -detected R g (pulse R m) := by
  let F := fun p => planeWave m.drift m.momentum p * (g p : ℂ)
  have hi : Integrable (fun p => (g p : ℂ)) (volume.restrict (window R)) := Integrable.ofReal hg
  have hj : IntegrableOn F (window R) volume :=
    hi.bdd_mul (planeWave_measurable _ _).aestronglyMeasurable
      (ae_of_all _ fun p => (norm_planeWave _ _ p).le)
  have he : detected R g (pulse R m) = ∫ p in rectangle R m.time, F p := by
    have heq : (fun p => pulse R m p * (g p : ℂ)) = (rectangle R m.time).indicator F :=
      funext fun p => (indicator_mul_left (i := p) (rectangle R m.time)
        (planeWave m.drift m.momentum) (fun p => (g p : ℂ))).symm
    rw [detected, heq, integral_indicator (rectangle_measurable _ _),
      Measure.restrict_restrict_of_subset (rectangle_subset ht)]
  rw [he, rectangle, Measure.volume_eq_prod, setIntegral_prod F (hj.mono_set (rectangle_subset ht))]
  unfold modeIntegral
  by_cases ht' : 0 ≤ m.time
  · rw [ite_eq_left ht', min_eq_left ht', max_eq_right ht',
      intervalIntegral.integral_of_le ht', integral_Ioc_eq_integral_Ioo]
  · have hn := le_of_not_ge ht'
    rw [ite_eq_right ht', min_eq_right hn, max_eq_left hn,
      intervalIntegral.integral_of_ge hn, integral_Ioc_eq_integral_Ioo]

theorem commutator_outside (x : ℝ) {X T : ℝ} (h : |T| ≤ |X|) :
    commutator x X T = 0 := by rw [commutator, ite_eq_right (not_lt.mpr h)]

theorem modeIntegral_limit (x A : ℝ) (ht : |m.time| ≤ R) :
    modeIntegral R (fun p => A * commutator x p.2 p.1) m =
      A * curve x m.drift m.momentum m.time := by
  rw [modeIntegral, curve, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro T hT
  have h : |T| ≤ R := by
    have hp := (abs_nonneg _).trans ht
    exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr hp) (abs_le.mp ht).1).trans hT.1,
      hT.2.trans (max_le hp (abs_le.mp ht).2)⟩
  dsimp only
  simp only [ofReal_mul, mul_left_comm (planeWave _ _ _) (A : ℂ), integral_const_mul]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro X hX
  have h' : R ≤ |X| := le_of_not_gt (fun h' => hX (abs_lt.mp h'))
  simp only [commutator_outside x (h.trans h'), ofReal_zero, mul_zero]

/-- Uniform in both momentum and drift, with a single positive radius for the
time interval and the spatial window in moving coordinates. -/
theorem quench_curve (hμ : Integrable weight μ) (hf : Spacelike μ)
    {c a d : ℝ} (hx : 0 < x) (hx' : x < 1) (hc : 0 < c) (ha : 0 < a)
    (hd : 0 < d) (hA : 0 ≤ A)
    (hm : ∀ k : ℕ, autocorrelation μ c (a + k * d) = A * (a + k * d) ^ (-2*x))
    (hR : 0 < R) :
    TendstoUniformlyOn (modeLoss μ R)
      (fun m => A * curve x m.drift m.momentum m.time) (𝓝[>] 0) {m | |m.time| ≤ R} := by
  have H := detector_universality hμ hf hx hx' hc ha hd hA hm hR
  rw [Metric.tendstoUniformlyOn_iff] at H ⊢
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, H ε hε] with σ hσ h
  intro m ht
  have hi : IntegrableOn (fun p : ℝ × ℝ => response μ σ p.2 p.1) (window R) volume := by
    rw [power_law_spectrum hμ (hf.front hμ) hx (by linarith) hc ha hd hA hm]
    exact response_power_integrable hx hx' hA hσ hR
  rw [← modeIntegral_limit x A (m := m) (R := R) ht, modeLoss,
    modeIntegral_eq hi ht, modeIntegral_eq (Integrable.const_mul (commutator_integrable hx hx' hR) A) ht]
  split_ifs
  · exact h _ (pulse_mem _ _)
  · rw [dist_neg_neg]
    exact h _ (pulse_mem _ _)

theorem commutator_neg_time (x X T : ℝ) : commutator x X (-T) = -commutator x X T := by
  rw [commutator, commutator, abs_neg, neg_sq]
  by_cases h : |X| < |T|
  · have hn := abs_pos.mp ((abs_nonneg X).trans_lt h)
    rw [ite_eq_left h, ite_eq_left h]
    rcases lt_or_gt_of_ne hn with hn | hn
    · rw [ite_eq_left (neg_pos.mpr hn), ite_eq_right (not_lt.mpr hn.le)]; ring
    · rw [ite_eq_right (not_lt.mpr (neg_nonpos.mpr hn.le)), ite_eq_left hn]; ring
  · rw [ite_eq_right h, ite_eq_right h, neg_zero]

theorem curve_zero_neg (x γ s : ℝ) : curve x γ 0 (-s) = curve x γ 0 s := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := s)
    (fun T => ∫ X : ℝ, (commutator x X T : ℂ))
  rw [neg_zero, intervalIntegral.integral_symm 0 (-s)] at h
  simp only [commutator_neg_time, ofReal_neg, integral_neg, intervalIntegral.integral_neg,
    neg_inj] at h
  simp only [curve, planeWave, wave, neg_zero, zero_mul, ofReal_zero, exp_zero, one_mul]
  exact h.symm

/-- The loss of the spatially uniform mode is independent of drift. -/
theorem curve_zero (hx : 0 < x) (hx' : x < 1) (γ s : ℝ) :
    curve x γ 0 s = ↑(lossAmplitude x * |s| ^ (2-2*x)) := by
  suffices h : curve x γ 0 |s| = ↑(lossAmplitude x * |s| ^ (2-2*x)) by
    rcases le_total 0 s with hs | hs
    · simpa only [abs_of_nonneg hs] using h
    · simpa only [abs_of_nonpos hs, curve_zero_neg] using h
  have e := modeIntegral_limit x 1 (R := |s|) (m := ⟨γ, 0, |s|⟩)
    (show |(|s|)| ≤ |s| by simp)
  simp only [modeIntegral, planeWave, wave, neg_zero, zero_mul, ofReal_zero, exp_zero,
    one_mul, ofReal_one, integral_complex_ofReal,
    intervalIntegral.integral_of_le (abs_nonneg s), integral_Ioc_eq_integral_Ioo] at e
  rw [← e, uniform_integral hx hx' (abs_nonneg s) le_rfl]

/-- The normalized uniform-field quench from measured Euclidean data. -/
theorem uniform_quench (hμ : Integrable weight μ) (hf : Spacelike μ)
    {c a d : ℝ} (hx : 0 < x) (hx' : x < 1) (hc : 0 < c) (ha : 0 < a)
    (hd : 0 < d) (hA : 0 ≤ A)
    (hm : ∀ k : ℕ, autocorrelation μ c (a + k * d) = A * (a + k * d) ^ (-2*x))
    (hR : 0 < R) (γ : ℝ) :
    TendstoUniformlyOn (fun σ s => modeLoss μ R σ ⟨γ, 0, s⟩)
      (fun s => (↑(A * (lossAmplitude x * |s| ^ (2-2*x))) : ℂ))
      (𝓝[>] 0) (Icc (-R) R) := by
  have h := quench_curve hμ hf hx hx' hc ha hd hA hm hR
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with σ hσ
  intro s hs
  simpa only [curve_zero hx hx', ofReal_mul] using
    hσ ⟨γ, 0, s⟩ (show |s| ≤ R from abs_le.mpr hs)

end Quench
end
