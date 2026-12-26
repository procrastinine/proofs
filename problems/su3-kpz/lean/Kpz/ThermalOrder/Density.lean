import Kpz.ThermalOrder.Response
import Kpz.ThermalTransport.FejerJoint

/-!
# Large variance at most times

If the time average of the variance grows faster than the time, the variance itself does so except on a set of times of density zero. The integral of the Fejér kernel over a set of times is bounded below
by means of widely spaced multiples of one frequency, whose cosines are nearly orthogonal.
-/

noncomputable section
namespace Kpz.ThermalTransport
open MeasureTheory Filter Set Real Kpz.Setting
open scoped Topology

theorem sin_nat (a : ℕ) (x : ℝ) : |sin (a*x)| ≤ a*|sin x| := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show ((a+1:ℕ):ℝ)*x = a*x+x by push_cast; ring,sin_add]
    have h₁ := abs_add_le (sin (a*x)*cos x) (cos (a*x)*sin x)
    rw [abs_mul,abs_mul] at h₁
    have h₂ : |sin (a*x)| *|cos x| ≤ a*|sin x| *1 := mul_le_mul ih (abs_cos_le_one x) (abs_nonneg _) (by positivity)
    have h₃ : |cos (a*x)| *|sin x| ≤ 1*|sin x| := mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)
    push_cast
    linarith

theorem one_sub_cos_nat (a : ℕ) (x : ℝ) : 1-cos (a*x) ≤ a^2*(1-cos x) := by
  have h (y : ℝ) : 1-cos y = 2*sin (y/2)^2 := by
    have := cos_two_mul (y/2)
    have h₁ := sin_sq_add_cos_sq (y/2)
    rw [show 2*(y/2) = y by ring] at this
    linarith
  rw [h,h x,show (a:ℝ)*x/2 = a*(x/2) by ring]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (sin_nat a (x/2)) 2
  rw [sq_abs,mul_pow,sq_abs] at h₁
  linarith

/-- The mean of an oscillation with many periods is small. -/
theorem cos_integral {ω T a : ℝ} (hT : 0 < T) (hω : 1 ≤ |ω| *T) (ha : a ≠ 0) : ∫ t in (0:ℝ)..T, cos (a*(ω*t)) ≤ T/|a| := by
  have hω₀ : ω ≠ 0 := by
    rintro rfl
    rw [abs_zero,zero_mul] at hω
    linarith
  have ha' : 0 < |a| := abs_pos.mpr ha
  have hd (t : ℝ) : HasDerivAt (fun t => sin (a*(ω*t))/(a*ω)) (cos (a*(ω*t))) t := by
    have k : HasDerivAt (fun t => a*(ω*t)) (a*(ω*1)) t := ((hasDerivAt_id t).const_mul ω).const_mul a
    refine (k.sin.div_const (a*ω)).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((by fun_prop : Continuous fun t => cos (a*(ω*t))).intervalIntegrable _ _),mul_zero,mul_zero,sin_zero,zero_div,sub_zero]
  refine (le_abs_self _).trans ?_
  rw [abs_div,abs_mul,div_le_div_iff₀ (mul_pos ha' (abs_pos.mpr hω₀)) ha']
  have h₁ := abs_sin_le_one (a*(ω*T))
  calc _ ≤ 1*|a| := mul_le_mul_of_nonneg_right h₁ ha'.le
    _ ≤ (|ω| *T)*|a| := mul_le_mul_of_nonneg_right hω ha'.le
    _ = _ := by ring

/-- A sum of cosines whose frequencies are widely spaced multiples of one frequency. -/
def spacedCos (m : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range m, cos (((m*(i+1):ℕ):ℝ)*x)

theorem spacedCos_continuous (m : ℕ) : Continuous (spacedCos m) := by
  unfold spacedCos
  fun_prop

theorem spacedCos_square {m : ℕ} (hm : 0 < m) {ω T : ℝ} (hT : 0 < T) (hω : 1 ≤ |ω| *T) : ∫ t in (0:ℝ)..T, spacedCos m (ω*t)^2 ≤ 2*m*T := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let f (i : ℕ) (t : ℝ) := cos (((m*(i+1):ℕ):ℝ)*(ω*t))
  have hf (i : ℕ) : Continuous (f i) := by fun_prop
  have he (t : ℝ) : spacedCos m (ω*t)^2 = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, f i t*f j t := by
    rw [spacedCos,sq,Finset.sum_mul_sum]
  simp only [he]
  have hfs (i : ℕ) : IntervalIntegrable (fun t => ∑ j ∈ Finset.range m, f i t*f j t) volume 0 T := (continuous_finsetSum _ fun j _ => (hf i).mul (hf j)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun i _ => hfs i]
  have hff (i j : ℕ) : IntervalIntegrable (fun t => f i t*f j t) volume 0 T := ((hf i).mul (hf j)).intervalIntegrable _ _
  have hrow (i : ℕ) (hi : i ∈ Finset.range m) : ∫ t in (0:ℝ)..T, ∑ j ∈ Finset.range m, f i t*f j t ≤ 2*T := by
    rw [intervalIntegral.integral_finsetSum fun j _ => hff i j]
    have hterm (j : ℕ) (_ : j ∈ Finset.range m) : ∫ t in (0:ℝ)..T, f i t*f j t ≤ (if j = i then T else 0)+T/m := by
      by_cases h : j = i
      · rw [ite_eq_left h]
        have : ∫ t in (0:ℝ)..T, f i t*f j t ≤ ∫ t in (0:ℝ)..T, 1 := by
          refine intervalIntegral.integral_mono_on hT.le (((hf i).mul (hf j)).intervalIntegrable _ _) intervalIntegrable_const fun t _ => (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _)
        rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_zero] at this
        have : 0 ≤ T/m := by positivity
        linarith
      · rw [ite_eq_right h,zero_add]
        let a : ℝ := (m*(i+1):ℕ)-(m*(j+1):ℕ)
        let b : ℝ := (m*(i+1):ℕ)+(m*(j+1):ℕ)
        have ha : (m:ℝ) ≤ |a| := by
          have e : a = m*((i:ℝ)-j) := by simp only [a]; push_cast; ring
          rw [e,abs_mul,abs_of_pos hm']
          have : (1:ℝ) ≤ |(i:ℝ)-j| := by
            have h₁ : (1:ℤ) ≤ |(i:ℤ)-j| := Int.one_le_abs (by omega)
            exact_mod_cast h₁
          exact le_mul_of_one_le_right hm'.le this
        have hb : (m:ℝ) ≤ |b| := by
          have : (m:ℝ) ≤ b := by
            simp only [b]
            push_cast
            nlinarith [show (0:ℝ) ≤ m*i by positivity,show (0:ℝ) ≤ m*j by positivity]
          exact this.trans (le_abs_self b)
        have hprod (t : ℝ) : f i t*f j t = (cos (a*(ω*t))+cos (b*(ω*t)))/2 := by
          simp only [f,a,b]
          rw [sub_mul,add_mul,cos_sub,cos_add]
          ring
        simp only [hprod]
        have i₁ : IntervalIntegrable (fun t => cos (a*(ω*t))) volume 0 T := (by fun_prop : Continuous fun t => cos (a*(ω*t))).intervalIntegrable _ _
        have i₂ : IntervalIntegrable (fun t => cos (b*(ω*t))) volume 0 T := (by fun_prop : Continuous fun t => cos (b*(ω*t))).intervalIntegrable _ _
        rw [intervalIntegral.integral_div,intervalIntegral.integral_add i₁ i₂]
        have k₁ := (cos_integral hT hω (a:=a) (abs_pos.mp (hm'.trans_le ha))).trans (div_le_div_of_nonneg_left hT.le hm' ha)
        have k₂ := (cos_integral hT hω (a:=b) (abs_pos.mp (hm'.trans_le hb))).trans (div_le_div_of_nonneg_left hT.le hm' hb)
        linarith
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left hi,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
    ring
  refine (Finset.sum_le_sum hrow).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

/-- A pointwise lower bound in terms of the spaced cosines. -/
theorem cos_lower {m : ℕ} (hm : 0 < m) (x : ℝ) {u : ℝ} (hu : 0 < u) : (m-u/2-spacedCos m x^2/(2*u))/(m:ℝ)^5 ≤ 1-cos x := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ : (m:ℝ)-spacedCos m x ≤ m^5*(1-cos x) := by
    have e : (m:ℝ)-spacedCos m x = ∑ i ∈ Finset.range m, (1-cos (((m*(i+1):ℕ):ℝ)*x)) := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      rfl
    rw [e]
    have hc : 0 ≤ 1-cos x := by linarith [cos_le_one x]
    refine (Finset.sum_le_sum (g:=fun _ => (m:ℝ)^4*(1-cos x)) fun i hi => (one_sub_cos_nat _ x).trans ?_).trans_eq ?_
    · refine mul_le_mul_of_nonneg_right ?_ hc
      have h₂ : m*(i+1) ≤ m^2 := by
        rw [sq]
        exact Nat.mul_le_mul_left m (Finset.mem_range.mp hi)
      have h₃ : (((m*(i+1):ℕ)):ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast h₂
      calc _ ≤ ((m:ℝ)^2)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h₃ 2
        _ = _ := by ring
    · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring
  have h₂ : spacedCos m x ≤ u/2+spacedCos m x^2/(2*u) := by
    have : 0 ≤ (spacedCos m x-u)^2/(2*u) := by positivity
    have e : (spacedCos m x-u)^2/(2*u) = u/2+spacedCos m x^2/(2*u)-spacedCos m x := by field_simp; ring
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The integral of the kernel over a set of times that fills a fixed fraction of an interval. -/
theorem fejer_subset {e : ℝ} (he : 0 < e) : ∃ c : ℝ, 0 < c ∧ ∀ (T ω : ℝ) (E : Set ℝ), 0 < T → MeasurableSet E → E ⊆ Icc 0 T → e*T ≤ volume.real E → c*T^2*(T/(1+T^2*ω^2)) ≤ ∫ t in E, Kpz.ThermalTransport.fejer t ω := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (8/e^2) 1)
  have hm₁ : (1:ℝ) < m := (le_max_right _ _).trans_lt hm
  have hm₂ : 8/e^2 < m := (le_max_left _ _).trans_lt hm
  have hm₀ : 0 < m := by
    have : (0:ℝ) < m := by linarith
    exact_mod_cast this
  have hm' : (0:ℝ) < m := by linarith
  refine ⟨min (e^3/16) (e/m^4),by positivity,fun T ω E hT hE hsub hsize => ?_⟩
  have hfin : volume E ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hsub)
  have : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using lt_top_iff_ne_top.mpr hfin⟩
  have hon {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f E := (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub
  have hconst (a : ℝ) : ∫ _ in E, a = a*volume.real E := by rw [setIntegral_const,smul_eq_mul,mul_comm]
  have hfe : Continuous fun t => Kpz.ThermalTransport.fejer t ω := by
    rcases eq_or_ne ω 0 with rfl | hω
    · simp only [Kpz.ThermalTransport.fejer_zero]
      fun_prop
    · simp only [Kpz.ThermalTransport.fejer_of_ne hω]
      fun_prop
  have hle : volume.real E ≤ T := by
    have := measureReal_mono (μ:=volume) hsub (by simp)
    simpa [hT.le] using this
  have hden : 0 < 1+T^2*ω^2 := by positivity
  rcases le_total (|ω| *T) 1 with hω | hω
  · let s := e*T/2
    have hs : 0 < s := by positivity
    have h₁ : ∫ t in E, (s^2/2-(Icc 0 s).indicator (fun _ => s^2/2) t) ≤ ∫ t in E, Kpz.ThermalTransport.fejer t ω := by
      refine setIntegral_mono_on ((integrable_const _).sub ((integrable_const _).indicator measurableSet_Icc)) (hon hfe) hE fun t ht => ?_
      have ht' := hsub ht
      by_cases h : t ∈ Icc 0 s
      · rw [indicator_of_mem h,sub_self]
        exact Kpz.ThermalTransport.fejer_nonneg t ω
      · rw [indicator_of_notMem h,sub_zero]
        have hst : s < t := by
          by_contra hc
          exact h ⟨ht'.1,not_lt.mp hc⟩
        have hb : |ω*t| ≤ 1 := by
          rw [abs_mul,abs_of_nonneg ht'.1]
          exact (mul_le_mul_of_nonneg_left ht'.2 (abs_nonneg _)).trans hω
        refine le_trans ?_ (Kpz.ThermalTransport.fejer_lower hb)
        gcongr
    have h₂ : ∫ t in E, (Icc 0 s).indicator (fun _ => s^2/2) t ≤ s^2/2*s := by
      calc _ ≤ ∫ t, (Icc 0 s).indicator (fun _ => s^2/2) t := setIntegral_le_integral ((integrable_indicator_iff measurableSet_Icc).mpr (by simp)) (ae_of_all _ fun t => indicator_nonneg (fun _ _ => by positivity) t)
        _ = _ := by
          rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]
          simp [hs.le]
          ring
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator measurableSet_Icc),hconst] at h₁
    have h₃ : s^2/2*(2*s) ≤ s^2/2*volume.real E := mul_le_mul_of_nonneg_left (by simp only [s]; linarith) (by positivity)
    have h₄ : T/(1+T^2*ω^2) ≤ T := div_le_self hT.le (by linarith [show 0 ≤ T^2*ω^2 by positivity])
    calc _ ≤ e^3/16*T^2*T := by gcongr; exact min_le_left _ _
      _ = s^2/2*(2*s)-s^2/2*s := by simp only [s]; ring
      _ ≤ _ := by linarith
  · have hω₀ : ω ≠ 0 := by
      rintro rfl
      rw [abs_zero,zero_mul] at hω
      linarith
    let u := m*e/2
    have hu : 0 < u := by positivity
    have hsc : Continuous fun t => spacedCos m (ω*t)^2 := ((spacedCos_continuous m).comp (by fun_prop)).pow 2
    have h₁ : ∫ t in E, (m-u/2-spacedCos m (ω*t)^2/(2*u))/(m:ℝ)^5 ≤ ∫ t in E, (1-cos (ω*t)) :=
      setIntegral_mono_on (hon (((continuous_const.sub (hsc.div_const _))).div_const _)) (hon (by fun_prop)) hE fun t _ => cos_lower hm₀ (ω*t) hu
    have h₂ : ∫ t in E, spacedCos m (ω*t)^2 ≤ 2*m*T := by
      refine le_trans ?_ (spacedCos_square hm₀ hT hω)
      rw [intervalIntegral.integral_of_le hT.le,← integral_Icc_eq_integral_Ioc]
      exact setIntegral_mono_set (hsc.continuousOn.integrableOn_compact isCompact_Icc) (ae_of_all _ fun t => sq_nonneg _) (ae_of_all _ fun t ht => hsub ht)
    rw [integral_div,integral_sub (integrable_const _) ((hon hsc).div_const _),integral_div,hconst] at h₁
    have h₃ : e*T/m^4 ≤ 2*∫ t in E, (1-cos (ω*t)) := by
      have k₁ : (m-u/2)*(e*T) ≤ (m-u/2)*volume.real E := by
        by_cases h : 0 ≤ m-u/2
        · exact mul_le_mul_of_nonneg_left hsize h
        · exfalso
          have he₁ : e ≤ 1 := le_of_mul_le_mul_right (by linarith) hT
          simp only [u] at h
          nlinarith
      have k₂ : (∫ t in E, spacedCos m (ω*t)^2)/(2*u) ≤ 2*T/e := by
        calc _ ≤ 2*m*T/(2*u) := by gcongr
          _ = _ := by simp only [u]; field_simp
      have k₃ : 2*T/e ≤ m*e*T/4 := by
        have : 8 ≤ m*e^2 := by
          rw [div_lt_iff₀ (by positivity)] at hm₂
          exact hm₂.le
        rw [div_le_iff₀ he]
        nlinarith
      have he₁ : e ≤ 1 := le_of_mul_le_mul_right (by linarith) hT
      have k₄ : m*(e*T)/2 ≤ (m-u/2)*volume.real E-(∫ t in E, spacedCos m (ω*t)^2)/(2*u) := by
        have : u/2*(e*T) ≤ m*(e*T)/4 := by
          simp only [u]
          nlinarith [show 0 < m*(e*T) by positivity]
        linarith
      have k₅ := (div_le_div_of_nonneg_right k₄ (show (0:ℝ) ≤ m^5 by positivity)).trans h₁
      calc _ = 2*(m*(e*T)/2/m^5) := by field_simp
        _ ≤ _ := by linarith
    have h₄ : ∫ t in E, Kpz.ThermalTransport.fejer t ω = 2*(∫ t in E, (1-cos (ω*t)))/ω^2 := by
      simp only [Kpz.ThermalTransport.fejer_of_ne hω₀]
      rw [integral_div,integral_const_mul]
    rw [h₄,le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    have h₅ : T^2*(T/(1+T^2*ω^2))*ω^2 ≤ T := by
      rw [mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ hden]
      linarith [show T^2*T*ω^2 = T*(T^2*ω^2) by ring]
    calc _ = min (e^3/16) (e/m^4)*(T^2*(T/(1+T^2*ω^2))*ω^2) := by ring
      _ ≤ e/m^4*T := mul_le_mul (min_le_right _ _) h₅ (by positivity) (by positivity)
      _ = _ := by ring

namespace Spectrum
variable {X : Spectrum}

/-- The integral of the variance over a set of times that fills a fixed fraction of an interval. -/
theorem variance_subset {e : ℝ} (he : 0 < e) : ∃ c : ℝ, 0 < c ∧ ∀ (X : Spectrum) (T : ℝ) (E : Set ℝ), 0 < T → MeasurableSet E → E ⊆ Icc 0 T → e*T ≤ volume.real E → c*T^2*X.diffusivity T ≤ ∫ t in E, X.variance 0 t := by
  obtain ⟨c,hc,h⟩ := fejer_subset he
  refine ⟨c,hc,fun X T E hT hE hsub hsize => ?_⟩
  have hfin : volume E ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hsub)
  have : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using lt_top_iff_ne_top.mpr hfin⟩
  have hcont := fejer_joint
  have hi : Integrable (Function.uncurry fun (t ω : ℝ) => Kpz.ThermalTransport.fejer t ω) ((volume.restrict E).prod (X.I 0)) := by
    refine Integrable.mono' (g:=fun _ => T^2) (integrable_const _) hcont.aestronglyMeasurable ?_
    have hm : MeasurableSet {z : ℝ × ℝ | ‖Function.uncurry (fun (t ω : ℝ) => Kpz.ThermalTransport.fejer t ω) z‖ ≤ T^2} := measurableSet_le hcont.norm.measurable measurable_const
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [ae_restrict_mem hE] with t ht
    exact ae_of_all _ fun ω => (Kpz.ThermalTransport.fejer_norm t ω).trans (pow_le_pow_left₀ (hsub ht).1 (hsub ht).2 2)
  have hswap := integral_integral_swap hi
  change c*T^2*(∫ ω, T/(1+T^2*ω^2) ∂X.I 0) ≤ ∫ t in E, ∫ ω, Kpz.ThermalTransport.fejer t ω ∂X.I 0
  rw [hswap,← integral_const_mul]
  have hf : Continuous fun ω : ℝ => T/(1+T^2*ω^2) := Continuous.div continuous_const (by fun_prop : Continuous fun ω : ℝ => 1+T^2*ω^2) fun ω => (by positivity : 0 < 1+T^2*ω^2).ne'
  refine integral_mono (((integrable_const T).mono' hf.aestronglyMeasurable (ae_of_all _ fun ω => ?_)).const_mul _) hi.integral_prod_right fun ω => h T ω E hT hE hsub hsize
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_self hT.le (by linarith [mul_nonneg (sq_nonneg T) (sq_nonneg ω)])

/-- The variance at zero momentum is a continuous function of the time. -/
theorem variance_time (X : Spectrum) : Continuous (X.variance 0) := by
  rw [continuous_iff_continuousAt]
  intro s
  refine continuousAt_of_dominated (F:=fun t ω => Kpz.ThermalTransport.fejer t ω) (bound:=fun _ => (|s|+1)^2) (Eventually.of_forall fun t => (fejer_joint.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable) ?_ (integrable_const _)
    (ae_of_all _ fun ω => (fejer_joint.comp (Continuous.prodMk continuous_id continuous_const)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds s one_pos] with t ht
  refine ae_of_all _ fun ω => (Kpz.ThermalTransport.fejer_norm t ω).trans ?_
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [Metric.mem_ball,Real.dist_eq] at ht
  have := abs_sub_abs_le_abs_sub t s
  linarith

/-- The variance grows faster than the time except on a set of times of density zero. -/
theorem Superdiffusive.density (h : X.Superdiffusive) (hc : Continuous (X.variance 0)) (M : ℝ) : Tendsto (fun T => volume.real {t | t ∈ Icc 0 T ∧ X.variance 0 t ≤ M*t}/T) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro e he
  obtain ⟨c,hc₀,hsub⟩ := variance_subset he
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (h.response.eventually_gt_atTop (|M|/c))
  refine ⟨max T₀ 0,fun T hT => ?_⟩
  have hT₁ : 0 < T := (le_max_right _ _).trans_lt hT
  have hD := hT₀ T ((le_max_left _ _).trans hT.le)
  let E := {t | t ∈ Icc 0 T ∧ X.variance 0 t ≤ M*t}
  have hE : MeasurableSet E := measurableSet_Icc.inter (measurableSet_le hc.measurable (by fun_prop))
  have hEs : E ⊆ Icc 0 T := fun t ht => ht.1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hT₁]
  by_contra hcon
  have h₁ := hsub X T E hT₁ hE hEs (not_lt.mp hcon)
  have hon {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f E := (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set hEs
  have hle : volume.real E ≤ T := by
    have := measureReal_mono (μ:=volume) hEs (by simp)
    simpa [hT₁.le] using this
  have h₂ : ∫ t in E, X.variance 0 t ≤ |M| *T*T := by
    calc _ ≤ ∫ _ in E, |M| *T := setIntegral_mono_on (hon hc) (hon continuous_const) hE fun t ht => ht.2.trans ((mul_le_mul_of_nonneg_right (le_abs_self M) ht.1.1).trans (mul_le_mul_of_nonneg_left ht.1.2 (abs_nonneg M)))
      _ = |M| *T*volume.real E := by rw [setIntegral_const,smul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  have h₃ : |M| < c*X.diffusivity T := by rwa [div_lt_iff₀ hc₀,mul_comm] at hD
  nlinarith [show 0 < T^2 by positivity]

end Spectrum
end Kpz.ThermalTransport
