module

public import Kpz.Profile.WavePainleveScale

/-!
# Gaussian limit of cubic Airy amplitudes

After the change of variable centered at the saddle, the exact exponent
and one polynomial bound supply an integrable majorant independent of the
length. The two cubic forms have different coefficients at the same
saddle. Both limits follow from one dominated convergence argument.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Kpz.Profile.Painleve

namespace Airy

variable {A B : ℝ → ℝ} {P : ℝ → Form ℝ} {p : ℝ}

private lemma Regular.eval_bound (hP : Regular P) (K : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ r ∈ Icc 0 (1/2), ∀ x y, |x| ≤ K → |y| ≤ K →
      |(P r).eval x y| ≤ D := by
  let T : Set (ℝ × ℝ × ℝ) := Icc 0 (1/2) ×ˢ (Icc (-K) K ×ˢ Icc (-K) K)
  have hc : IsCompact T := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let f := fun u : ℝ × ℝ × ℝ => (P u.1).eval u.2.1 u.2.2
  have hf : ContinuousOn f T := by
    intro u hu
    have hn : u.1 ≠ 1 := ne_of_lt (lt_of_le_of_lt hu.1.2 (by norm_num))
    have h : ContinuousAt f u :=
      hP.eval_limit hn continuousAt_fst (continuousAt_fst.comp continuousAt_snd)
        (continuousAt_snd.comp continuousAt_snd)
    exact h.continuousWithinAt
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn hf
  refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro r hr x y hx hy
  exact (hD (r,x,y) ⟨hr,abs_le.mp hx,abs_le.mp hy⟩).trans (le_max_right _ _)

lemma power_envelope (t : ℝ) : (1+|t|)^3 ≤ 8 * (1+t^4) := by
  rcases le_total |t| 1 with h|h
  · have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+|t|) (add_le_add_right h 1) 3
    linarith [show 0 ≤ t^4 by positivity]
  have h₁ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+|t|) (add_le_add_left h |t|) 3
  have h₂ := pow_le_pow_right₀ h (by omega : 3 ≤ 4)
  rw [show |t|^4 = t^4 by rw [← abs_pow,abs_of_nonneg (by positivity)]] at h₂
  linarith

private def majorant (D t : ℝ) :=
  8 * D * (1+t^4) * Real.exp (-(1/8)*t^2)

private lemma majorant_integrable (D : ℝ) : Integrable (majorant D) := by
  have he := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/8)
  have hp := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/8)
    (by norm_num : (-1:ℝ)<((4:ℕ):ℝ))
  simp only [Real.rpow_natCast] at hp
  convert (he.add hp).const_mul (8*D) using 1
  funext t
  simp only [majorant,Pi.add_apply]
  ring

private lemma Asymptotics.dominated (h : Asymptotics A B) (hP : Regular P) :
    ∃ D : ℝ, ∀ p, 1 ≤ p → ∀ t, ‖localized A B P p t‖ ≤ majorant D t := by
  obtain ⟨C,hc,hC⟩ := h.bounds
  obtain ⟨D,hd,hD⟩ := hP.eval_bound (18*C)
  refine ⟨D,?_⟩
  intro p hp t
  have hp' := zero_lt_one.trans_le hp
  by_cases ht : t ∈ window p
  · obtain ⟨h₁,h₂,h₃⟩ := scale_bounds hp ht
    have hr := Ioc_subset_Icc_self ((in_window hp').mp ht)
    obtain ⟨ha,hb⟩ := hC _ (center_pos hp' ht).le
    let x := scaledA A (center p t) / scale p (center p t)
    let y := scaledB B (center p t) * scale p (center p t)
    let s := 1+|t|
    have hs : 0 < s := by unfold s; positivity
    have hx : |x/s| ≤ 18*C := by
      rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
      unfold x
      rw [div_eq_mul_inv,abs_mul,abs_of_pos (inv_pos.mpr h₁)]
      exact (mul_le_mul ha h₃ (inv_pos.mpr h₁).le hc.le).trans_eq (by unfold s; ring)
    have hy : |y/s| ≤ 18*C := by
      rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
      unfold y
      rw [abs_mul,abs_of_pos h₁]
      refine (mul_le_mul hb h₂ h₁.le hc.le).trans ?_
      unfold s
      nlinarith [mul_nonneg hc.le (abs_nonneg t)]
    have he := hD _ hr _ _ hx hy
    have hv : |(P (position p t)).eval x y| ≤ 8*D*(1+t^4) := by
      have he' := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ s^3)
      rw [← abs_of_nonneg (show 0 ≤ s^3 by positivity), ← abs_mul,
        ← Form.homogeneous,mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hs.ne',
        abs_of_nonneg (show 0 ≤ s^3 by positivity)] at he'
      exact he'.trans ((mul_le_mul_of_nonneg_right (power_envelope t) hd.le).trans_eq (by ring))
    rw [localized,indicator_of_mem ht,focused,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),
      majorant,mul_comm (Real.exp _)]
    exact mul_le_mul hv (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (curvature_min hr)) (sq_nonneg t)))
      (Real.exp_pos _).le (by positivity)
  rw [localized,indicator_of_notMem ht,norm_zero,majorant]
  positivity

lemma Equation.localized_measurable (h : Equation A B) (hP : Regular P) (hp : 0 < p) :
    AEStronglyMeasurable (localized A B P p) volume := by
  have hs : MeasurableSet (window p) := measurableSet_Ioc
  rw [localized,aestronglyMeasurable_indicator_iff hs]
  refine ContinuousOn.aestronglyMeasurable ?_ hs
  have he : EqOn (focused A B P p)
      (fun t => p^3 * Real.exp (8/27*(p^2)^3) * amplitude A B P (p^2) (center p t)) (window p) :=
    fun _ ht => focused_eq hp (center_pos hp ht).le
  refine ContinuousOn.congr ?_ he
  intro t ht
  have hr : position p t ≠ 1 := ne_of_lt (lt_of_le_of_lt ((in_window hp).mp ht).2 (by norm_num))
  have hc : ContinuousAt (center p) t := by unfold center; fun_prop
  exact (((h.amplitude_continuous hP hr).comp hc).const_mul _).continuousWithinAt

lemma localized_integral (hp : 0 < p) :
    ∫ t, localized A B P p t =
      (∫ v in (0:ℝ)..(p^2)^2/2, amplitude A B P (p^2) v) * (p^2) *
        Real.exp (8/27*(p^2)^3) := by
  have he : EqOn (focused A B P p)
      (fun t => p^3 * Real.exp (8/27*(p^2)^3) * amplitude A B P (p^2) (center p t)) (window p) :=
    fun _ ht => focused_eq hp (center_pos hp ht).le
  have hl : (0-p^4/9)/p ≤ (p^4/2-p^4/9)/p :=
    div_le_div_of_nonneg_right (by linarith [show 0 ≤ p^4 by positivity]) hp.le
  have h₁ : p*((0-p^4/9)/p)+p^4/9 = 0 := by field_simp; ring
  have h₂ : p*((p^4/2-p^4/9)/p)+p^4/9 = (p^2)^2/2 := by field_simp; ring
  rw [localized,integral_indicator (show MeasurableSet (window p) from measurableSet_Ioc),
    setIntegral_congr_fun (show MeasurableSet (window p) from measurableSet_Ioc) he,integral_const_mul,window,
    ← intervalIntegral.integral_of_le hl]
  unfold center
  rw [intervalIntegral.integral_comp_mul_add _ hp.ne',h₁,h₂,smul_eq_mul]
  field_simp

def truncated (A B : ℝ → ℝ) (P : ℝ → Form ℝ) (y : ℝ) :=
  ∫ v in (0:ℝ)..y^2/2, amplitude A B P y v

theorem Asymptotics.laplace (h : Asymptotics A B) (hP : Regular P) :
    Cubic (truncated A B P) 1 (8/27)
      (Real.sqrt (Real.pi / (9/4)) * (P (1/9)).eval saddle (-(saddle/3))) := by
  obtain ⟨D,hD⟩ := h.dominated hP
  have hm : ∀ᶠ p in atTop, AEStronglyMeasurable (localized A B P p) volume :=
    (eventually_gt_atTop (0:ℝ)).mono fun _ hp => h.localized_measurable hP hp
  have hb : ∀ᶠ p in atTop, ∀ᵐ t, ‖localized A B P p t‖ ≤ majorant D t :=
    (eventually_ge_atTop (1:ℝ)).mono fun p hp => Eventually.of_forall (hD p hp)
  have ht := tendsto_integral_filter_of_dominated_convergence (majorant D) hm hb
    (majorant_integrable D) (Eventually.of_forall (h.localized_limit hP))
  rw [integral_mul_const,integral_gaussian] at ht
  unfold Cubic
  refine (ht.comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [Function.comp_apply, localized_integral (Real.sqrt_pos.mpr hy),Real.sq_sqrt hy.le,pow_one]
  rfl

lemma saddle_constant :
    Real.sqrt (Real.pi / (9/4)) * saddle^3 = Real.sqrt 3 / (4 * Real.pi) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have h₀ : Real.sqrt (9/4) = 3/2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [Real.sqrt_div hπ.le,h₀,saddle,airyFactor]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3), Real.sq_sqrt hπ.le]
  ring

theorem Asymptotics.leading_limit (h : Asymptotics A B) :
    Cubic (truncated A B leading) 1 (8/27) (Real.sqrt 3 / (4 * Real.pi)) := by
  simpa only [leading,Form.eval,one_mul,zero_mul,add_zero,saddle_constant] using h.laplace leading_regular

theorem Asymptotics.remainder_limit (h : Asymptotics A B) :
    Cubic (truncated A B remainder) 1 (8/27) (27 * Real.sqrt 3 / (2 * Real.pi)) := by
  have he : Real.sqrt (Real.pi / (9/4)) * (remainder (1/9)).eval saddle (-(saddle/3)) =
      27 * Real.sqrt 3 / (2 * Real.pi) := by
    rw [at_saddle, ← mul_left_comm, saddle_constant]
    ring
  rw [← he]
  exact h.laplace remainder_regular

end Airy

end Kpz.Profile.Painleve
