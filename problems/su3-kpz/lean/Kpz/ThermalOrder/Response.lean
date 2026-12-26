import Kpz.ThermalCorrected.ApproximateCut
import Kpz.ThermalTransport.CurrentVariance
import Kpz.ThermalOrder.Quiet

/-!
# A lower bound on the integrated current from one test vector

A vector with a large overlap with the current and a small time derivative forces the variance of the integrated current to grow. The comparison with a finite system uses the correlation function up
to a finite time only.
-/

noncomputable section
namespace Kpz.ThermalTransport
open MeasureTheory Filter Set Real Kpz.Setting Kpz.ThermalCurrent Kpz.ThermalTransport.timeSum
open scoped Topology InnerProductSpace

/-- The kernel of the squared time integral of one frequency. -/
theorem square_cos (t ω : ℝ) : squareIntegral (fun u => cos (ω*u)) t = fejer t ω := by
  unfold squareIntegral
  rcases eq_or_ne ω 0 with rfl | hω
  · simp only [zero_mul,cos_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
    rw [fejer_zero,sq]
  have h₁ (u : ℝ) : ∫ v in (0:ℝ)..t, cos (ω*(u-v)) = (sin (ω*u)-sin (ω*(u-t)))/ω := by
    have hd (v : ℝ) : HasDerivAt (fun v => -(sin (ω*(u-v))/ω)) (cos (ω*(u-v))) v := by
      have k₁ : HasDerivAt (fun v => ω*(u-v)) (ω*(-1)) v := ((hasDerivAt_id v).const_sub u).const_mul ω
      refine ((k₁.sin.div_const ω).neg).congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) ((by fun_prop : Continuous fun v => cos (ω*(u-v))).intervalIntegrable _ _),sub_zero]
    ring
  simp only [h₁]
  have hd (u : ℝ) : HasDerivAt (fun u => (cos (ω*(u-t))-cos (ω*u))/ω^2) ((sin (ω*u)-sin (ω*(u-t)))/ω) u := by
    have k₁ : HasDerivAt (fun u => ω*u) (ω*1) u := (hasDerivAt_id u).const_mul ω
    have k₂ : HasDerivAt (fun u => ω*(u-t)) (ω*1) u := ((hasDerivAt_id u).sub_const t).const_mul ω
    refine ((k₂.cos.sub k₁.cos).div_const (ω^2)).congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) ((by fun_prop : Continuous fun u => (sin (ω*u)-sin (ω*(u-t)))/ω).intervalIntegrable _ _),fejer_of_ne hω]
  simp only [sub_self,mul_zero,cos_zero,zero_sub]
  rw [show ω*-t = -(ω*t) by ring,cos_neg]
  ring

/-- The squared time integral of a finite superposition of frequencies. -/
theorem square_measure (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : squareIntegral (fun u => ∫ ω, cos (ω*u) ∂μ) t = ∫ ω, fejer t ω ∂μ := by
  have hfin : IsFiniteMeasure (volume.restrict (uIoc 0 t)) := by
    rw [uIoc]
    infer_instance
  have hcont (u : ℝ) : Continuous fun ω => ∫ v in (0:ℝ)..t, cos (ω*(u-v)) := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  have h₁ (u : ℝ) : ∫ v in (0:ℝ)..t, ∫ ω, cos (ω*(u-v)) ∂μ = ∫ ω, (∫ v in (0:ℝ)..t, cos (ω*(u-v))) ∂μ := by
    refine intervalIntegral_integral_swap (f:=fun v ω => cos (ω*(u-v))) ?_
    exact Integrable.mono' (g:=fun _ => 1) (integrable_const _) (by fun_prop : Continuous (Function.uncurry fun (v ω : ℝ) => cos (ω*(u-v)))).aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (abs_cos_le_one _))
  have hj : Continuous (Function.uncurry fun (u ω : ℝ) => ∫ v in (0:ℝ)..t, cos (ω*(u-v))) := by
    have : Continuous fun z : ℝ × ℝ => ∫ v in (0:ℝ)..t, cos (z.2*(z.1-v)) := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
    exact this
  unfold squareIntegral
  simp only [h₁]
  rw [intervalIntegral_integral_swap (f:=fun u ω => ∫ v in (0:ℝ)..t, cos (ω*(u-v)))]
  · exact integral_congr_ae (ae_of_all _ fun ω => square_cos t ω)
  · refine Integrable.mono' (g:=fun _ => |t|) (integrable_const _) hj.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) fun v _ => (Real.norm_eq_abs _).trans_le (abs_cos_le_one _)).trans_eq ?_
    rw [one_mul,sub_zero]

/-- The time integral of a realized measure has the Fejér variance. -/
theorem realized_square {μ : Measure ℝ} [IsFiniteMeasure μ] (F : Realization μ) (t : ℝ) : ‖timeSum F.V t F.x‖^2 = ∫ ω, fejer t ω ∂μ := by
  rw [timeSum,integrated_kernel F.group,← square_measure]
  congr 1
  funext u
  rw [← F.spectral.charFun_sm,F.measure,integral_cos_eq_re_charFun]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : ℝ → H →L[ℂ] H}

/-- An overlap with a slowly moving vector is bounded by the time integrals of the current. -/
theorem timeSum.overlap (hv : Inputs.UGroup V) {b y : H} (hy : ∀ t, HasDerivAt (fun u => V u b) (V t y) t) (x : H) {T : ℝ} (hT : 0 ≤ T) :
    T*‖⟪x,b⟫_ℂ‖ ≤ ‖timeSum V T x‖*‖b‖+(∫ s in (0:ℝ)..T, ‖timeSum V s x‖)*‖y‖ := by
  have hS (t : ℝ) : HasDerivAt (fun t => timeSum V t x) (V t x) t :=
    intervalIntegral.integral_hasDerivAt_right ((hv.cont x).intervalIntegrable _ _) ((hv.cont x).stronglyMeasurableAtFilter _ _) (hv.cont x).continuousAt
  have hSc : Continuous fun t => timeSum V t x := continuous_iff_continuousAt.mpr fun t => (hS t).continuousAt
  have hi (t : ℝ) : ⟪V t x,V t b⟫_ℂ = ⟪x,b⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,hv.adj,← mul_apply_eq_comp,← hv.add,neg_add_cancel,hv.zero]
    rfl
  have hd (t : ℝ) : HasDerivAt (fun t => ⟪timeSum V t x,V t b⟫_ℂ) (⟪timeSum V t x,V t y⟫_ℂ+⟪x,b⟫_ℂ) t := by
    have := (hS t).inner ℂ (hy t)
    rwa [hi] at this
  have hc : Continuous fun t => ⟪timeSum V t x,V t y⟫_ℂ := hSc.inner (hv.cont y)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t (_ : t ∈ uIcc 0 T) => hd t) ((hc.add continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,intervalIntegral.integral_const,sub_zero] at h
  have hz : timeSum V 0 x = 0 := by simp [timeSum]
  rw [hz,inner_zero_left,sub_zero] at h
  have h₁ : ‖∫ t in (0:ℝ)..T, ⟪timeSum V t x,V t y⟫_ℂ‖ ≤ (∫ s in (0:ℝ)..T, ‖timeSum V s x‖)*‖y‖ := by
    rw [← intervalIntegral.integral_mul_const]
    refine (intervalIntegral.norm_integral_le_integral_norm hT).trans (intervalIntegral.integral_mono_on hT (hc.norm.intervalIntegrable _ _) ((hSc.norm.mul continuous_const).intervalIntegrable _ _) fun t _ => ?_)
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hv.norm_map])
  have h₂ : ‖⟪timeSum V T x,V T b⟫_ℂ‖ ≤ ‖timeSum V T x‖*‖b‖ := (norm_inner_le_norm _ _).trans_eq (by rw [hv.norm_map])
  have h₃ : T*‖⟪x,b⟫_ℂ‖ = ‖T•⟪x,b⟫_ℂ‖ := by rw [norm_smul,Real.norm_of_nonneg hT]
  rw [h₃,show T•⟪x,b⟫_ℂ = ⟪timeSum V T x,V T b⟫_ℂ-∫ t in (0:ℝ)..T, ⟪timeSum V t x,V t y⟫_ℂ by rw [← h,add_sub_cancel_left]]
  exact (norm_sub_le _ _).trans (add_le_add h₂ h₁)

/-- The variance up to the time `2T` is large if a test vector has a large overlap with the current, is not too large and moves slowly. -/
theorem timeSum.Probe.lower {μ : Measure ℝ} [IsFiniteMeasure μ] {F : Realization μ} {T D : ℝ} (R : Probe F (2*T) D) (hD : 0 ≤ D) (hT : 0 < T) {b y : R.H}
    (hy : ∀ t, HasDerivAt (fun u => R.V u b) (R.V t y) t) :
    T^3*‖⟪R.x,b⟫_ℂ‖^2 ≤ 12*(‖b‖^2+T^2*‖y‖^2)*((∫ s in (0:ℝ)..2*T, ∫ ω, fejer s ω ∂μ)+2*T*D^2) := by
  let m (s : ℝ) := ‖timeSum R.V s R.x‖
  let v (s : ℝ) := ∫ ω, fejer s ω ∂μ
  have h2 : (0:ℝ) ≤ 2*T := by linarith
  have hcont {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {V : ℝ → K →L[ℂ] K} (hv : Inputs.UGroup V) (x : K) : Continuous fun t => timeSum V t x :=
    continuous_iff_continuousAt.mpr fun t => (intervalIntegral.integral_hasDerivAt_right ((hv.cont x).intervalIntegrable _ _) ((hv.cont x).stronglyMeasurableAtFilter _ _) (hv.cont x).continuousAt).continuousAt
  have hm : Continuous m := (hcont R.group R.x).norm
  have hv : Continuous v := by
    have : v = fun s => ‖timeSum F.V s F.x‖^2 := funext fun s => (realized_square F s).symm
    rw [this]
    exact (hcont F.group F.x).norm.pow 2
  have hm₀ (s : ℝ) : 0 ≤ m s := norm_nonneg _
  have hsq (s : ℝ) (hs : s ∈ Icc 0 (2*T)) : m s^2 ≤ 2*v s+2*D^2 := by
    have h := R.close.bound R.group F.group hD hs.1 hs.2
    have h₁ : s*(D/(2*T)) ≤ D := by
      rw [mul_div_assoc',div_le_iff₀ (by linarith),mul_comm D]
      exact mul_le_mul_of_nonneg_right hs.2 hD
    have h₂ : v s = ‖timeSum F.V s F.x‖^2 := (realized_square F s).symm
    rw [h₂]
    calc _ ≤ (‖timeSum F.V s F.x‖+D)^2 := pow_le_pow_left₀ (hm₀ s) (h.trans (by linarith)) 2
      _ ≤ _ := by linarith [sq_nonneg (‖timeSum F.V s F.x‖-D),sq_nonneg (‖timeSum F.V s F.x‖+D)]
  let M := ∫ s in (0:ℝ)..2*T, m s^2
  have hM : M ≤ 2*((∫ s in (0:ℝ)..2*T, v s)+2*T*D^2) := by
    calc _ ≤ ∫ s in (0:ℝ)..2*T, (2*v s+2*D^2) := intervalIntegral.integral_mono_on h2 ((hm.pow 2).intervalIntegrable _ _) (((hv.const_mul 2).add continuous_const).intervalIntegrable _ _) hsq
      _ = _ := by
        rw [intervalIntegral.integral_add ((hv.const_mul 2).intervalIntegrable _ _) intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
        ring
  have hM₀ : 0 ≤ M := intervalIntegral.integral_nonneg h2 fun s _ => sq_nonneg _
  have hint (τ : ℝ) (hτ : τ ∈ Icc 0 (2*T)) : (∫ s in (0:ℝ)..τ, m s)^2 ≤ 2*T*M := by
    let J := ∫ s in (0:ℝ)..τ, m s
    have h₀ : 0 ≤ J := intervalIntegral.integral_nonneg hτ.1 fun s _ => hm₀ s
    have h₁ : ∫ s in (0:ℝ)..τ, m s^2 ≤ M := by
      have : (∫ s in (0:ℝ)..τ, m s^2)+∫ s in τ..2*T, m s^2 = ∫ s in (0:ℝ)..2*T, m s^2 := intervalIntegral.integral_add_adjacent_intervals ((hm.pow 2).intervalIntegrable (μ:=volume) 0 τ) ((hm.pow 2).intervalIntegrable (μ:=volume) τ (2*T))
      have h₂ : 0 ≤ ∫ s in τ..2*T, m s^2 := intervalIntegral.integral_nonneg hτ.2 fun s _ => sq_nonneg _
      simp only [M]
      linarith
    rcases eq_or_lt_of_le hτ.1 with h | h
    · rw [← h,intervalIntegral.integral_same,zero_pow two_ne_zero]
      positivity
    · let a := J/τ
      have h₂ : 0 ≤ ∫ s in (0:ℝ)..τ, (m s-a)^2 := intervalIntegral.integral_nonneg hτ.1 fun s _ => sq_nonneg _
      have h₃ : ∫ s in (0:ℝ)..τ, (m s-a)^2 = (∫ s in (0:ℝ)..τ, m s^2)-2*a*J+τ*a^2 := by
        have e : (fun s => (m s-a)^2) = fun s => m s^2-2*a*m s+a^2 := funext fun s => by ring
        have i₁ : IntervalIntegrable (fun s => m s^2) volume 0 τ := (hm.pow 2).intervalIntegrable _ _
        have i₂ : IntervalIntegrable (fun s => 2*a*m s) volume 0 τ := (hm.const_mul _).intervalIntegrable _ _
        rw [e,intervalIntegral.integral_add (i₁.sub i₂) intervalIntegrable_const,intervalIntegral.integral_sub i₁ i₂,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      have h₄ : 2*a*J-τ*a^2 = J^2/τ := by
        simp only [a]
        field_simp
        ring
      have h₅ : J^2/τ ≤ M := by linarith
      rw [div_le_iff₀ h] at h₅
      calc _ ≤ M*τ := h₅
        _ ≤ M*(2*T) := mul_le_mul_of_nonneg_left hτ.2 hM₀
        _ = _ := by ring
  let a := ‖⟪R.x,b⟫_ℂ‖
  have hpoint (τ : ℝ) (hτ : τ ∈ Icc 0 (2*T)) : a^2*τ^2 ≤ 2*‖b‖^2*m τ^2+4*T*M*‖y‖^2 := by
    have h := timeSum.overlap R.group hy R.x hτ.1
    have h₀ : 0 ≤ ∫ s in (0:ℝ)..τ, m s := intervalIntegral.integral_nonneg hτ.1 fun s _ => hm₀ s
    calc _ = (τ*a)^2 := by ring
      _ ≤ (m τ*‖b‖+(∫ s in (0:ℝ)..τ, m s)*‖y‖)^2 := pow_le_pow_left₀ (mul_nonneg hτ.1 (norm_nonneg _)) h 2
      _ ≤ 2*(m τ*‖b‖)^2+2*((∫ s in (0:ℝ)..τ, m s)*‖y‖)^2 := by linarith [sq_nonneg (m τ*‖b‖-(∫ s in (0:ℝ)..τ, m s)*‖y‖)]
      _ = 2*‖b‖^2*m τ^2+2*(∫ s in (0:ℝ)..τ, m s)^2*‖y‖^2 := by ring
      _ ≤ 2*‖b‖^2*m τ^2+2*(2*T*M)*‖y‖^2 := by
        have := hint τ hτ
        gcongr
      _ = _ := by ring
  have i₁ : IntervalIntegrable (fun τ : ℝ => a^2*τ^2) volume 0 (2*T) := (by fun_prop : Continuous fun τ : ℝ => a^2*τ^2).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun τ => 2*‖b‖^2*m τ^2) volume 0 (2*T) := ((hm.pow 2).const_mul _).intervalIntegrable _ _
  have hI := intervalIntegral.integral_mono_on h2 i₁ (i₂.add (intervalIntegrable_const (c:=4*T*M*‖y‖^2))) hpoint
  rw [intervalIntegral.integral_const_mul,integral_pow,intervalIntegral.integral_add i₂ intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at hI
  have h₁ : T^3*a^2 ≤ 6*(‖b‖^2+T^2*‖y‖^2)*M := by
    have e₁ : 0 ≤ ‖b‖^2*M := by positivity
    have e₂ : 0 ≤ T^2*‖y‖^2*M := by positivity
    have e₃ : 0 ≤ T^3*a^2 := by positivity
    norm_num at hI
    change a^2*((2*T)^3/3) ≤ 2*‖b‖^2*M+2*T*(4*T*M*‖y‖^2) at hI
    linarith [show a^2*((2*T)^3/3) = 8/3*(T^3*a^2) by ring,show 2*T*(4*T*M*‖y‖^2) = 8*(T^2*‖y‖^2*M) by ring]
  refine h₁.trans ((mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq (by ring))

namespace Spectrum
variable (X : Spectrum)

theorem diffusivity_integrable {T : ℝ} (hT : 0 < T) : Integrable (fun ω : ℝ => T/(1+T^2*ω^2)) (X.I 0) := by
  have hf : Continuous fun ω : ℝ => T/(1+T^2*ω^2) := Continuous.div continuous_const (by fun_prop : Continuous fun ω : ℝ => 1+T^2*ω^2) fun ω => (by positivity : 0 < 1+T^2*ω^2).ne'
  refine (integrable_const T).mono' hf.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_self hT.le (by linarith [mul_nonneg (sq_nonneg T) (sq_nonneg ω)])

theorem diffusivity_nonneg {T : ℝ} (hT : 0 < T) : 0 ≤ X.diffusivity T := integral_nonneg fun ω => by positivity

/-- The product of the time and the current response is monotone. -/
theorem diffusivity_mono {s T : ℝ} (hs : 0 < s) (hT : s ≤ T) : s*X.diffusivity s ≤ T*X.diffusivity T := by
  have hT₀ := hs.trans_le hT
  unfold diffusivity
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono ((X.diffusivity_integrable hs).const_mul _) ((X.diffusivity_integrable hT₀).const_mul _) fun ω => ?_
  change s*(s/(1+s^2*ω^2)) ≤ T*(T/(1+T^2*ω^2))
  rw [mul_div_assoc',mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_self_le_mul_self hs.le hT
  linarith

/-- The variance at momentum zero is bounded by the current response at every later time. -/
theorem variance_response {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T) (hsT : s ≤ T) : X.variance 0 s ≤ 8*T*X.diffusivity T := by
  have hp (ω : ℝ) : fejer s ω ≤ 8*T*(T/(1+T^2*ω^2)) := by
    have h₁ : fejer s ω ≤ T^2 := (fejer_le_sq s ω).trans (pow_le_pow_left₀ hs hsT 2)
    have h₂ : ω^2*fejer s ω ≤ 4 := by
      rw [fejer_mul]
      linarith [neg_one_le_cos (ω*s)]
    rw [mul_div_assoc',le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg T]
  unfold variance diffusivity
  rw [← integral_const_mul]
  exact integral_mono (X.fejer_integrable 0 s) ((X.diffusivity_integrable hT).const_mul _) hp

/-- The time average of the variance at momentum zero is bounded by the current response. -/
theorem variance_diffusivity {T : ℝ} (hT : 0 < T) : ∫ s in (0:ℝ)..T, X.variance 0 s ≤ 8*T^2*X.diffusivity T := by
  refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const (C:=8*T*X.diffusivity T) fun s hs => ?_).trans_eq (by rw [sub_zero,abs_of_pos hT]; ring))
  rw [uIoc_of_le hT.le] at hs
  rw [Real.norm_of_nonneg (X.variance_nonneg 0 s)]
  exact X.variance_response hs.1.le hT hs.2

/-- The time average of the variance grows faster than the time. -/
def Superdiffusive : Prop := Tendsto (fun T : ℝ => T⁻¹^2*∫ s in (0:ℝ)..T, X.variance 0 s) atTop atTop

variable {X}

theorem Superdiffusive.response (h : X.Superdiffusive) : Tendsto X.diffusivity atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (h.atTop_div_const (show (0:ℝ) < 8 by norm_num))
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [div_le_iff₀ (by norm_num),inv_pow,inv_mul_le_iff₀ (by positivity)]
  linarith [X.variance_diffusivity hT]

end Spectrum
end Kpz.ThermalTransport
