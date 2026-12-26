import Kpz.ThermalTransport.Charge
import Kpz.ThermalTransport.Spatial

/-!
# The variance of the integrated current at a fixed momentum

The change of the spin spectrum in a time `t` is, by the Ward identity, the
squared lattice momentum times the integral of the current spectrum against a
Fejér kernel. This integral is the variance of the current of momentum `k`
integrated up to the time `t`. It has the size of the spectral mass below the
frequency `1/t` times `t²`, and it depends on the momentum in a Lipschitz way
as long as the first spatial moment of the current correlation is finite.
-/

noncomputable section

open Real MeasureTheory Set Filter Kpz.Setting
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

/-- The Fejér kernel `2(1 - cos ωt)/ω²`, written as a time integral. -/
def fejer (t ω : ℝ) : ℝ := ∫ s in (0:ℝ)..t, 2*(t-s)*cos (ω*s)

lemma fejer_mul (t ω : ℝ) : ω^2*fejer t ω = 2*(1 - cos (ω*t)) := by
  have hd (s : ℝ) : HasDerivAt (fun s => 2*(t-s)*(ω*sin (ω*s)) - 2*cos (ω*s))
      (ω^2*(2*(t-s)*cos (ω*s))) s := by
    have h₁ : HasDerivAt (fun s => ω*s) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    have h₂ : HasDerivAt (fun s => 2*(t-s)) (-2) s := by
      have := ((hasDerivAt_id s).const_sub t).const_mul 2
      simpa using this
    refine ((h₂.mul (h₁.sin.const_mul ω)).sub (h₁.cos.const_mul 2)).congr_deriv ?_
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s ∈ uIcc 0 t) => hd s)
    ((by fun_prop : Continuous fun s => ω^2*(2*(t-s)*cos (ω*s))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  rw [fejer,h]
  simp only [sub_self,mul_zero,zero_mul,sin_zero,cos_zero,zero_sub]
  ring

lemma fejer_zero (t : ℝ) : fejer t 0 = t^2 := by
  have hd (s : ℝ) : HasDerivAt (fun s => 2*t*s - s^2) (2*(t-s)*cos (0*s)) s := by
    refine (((hasDerivAt_id s).const_mul (2*t)).sub (hasDerivAt_pow 2 s)).congr_deriv ?_
    rw [zero_mul,cos_zero]; push_cast; ring
  rw [fejer,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s ∈ uIcc 0 t) => hd s)
    ((by fun_prop : Continuous fun s => 2*(t-s)*cos (0*s)).intervalIntegrable _ _)]
  ring

lemma fejer_of_ne {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) : fejer t ω = 2*(1 - cos (ω*t))/ω^2 := by
  rw [eq_div_iff (by positivity),mul_comm,fejer_mul]

lemma fejer_nonneg (t ω : ℝ) : 0 ≤ fejer t ω := by
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [fejer_zero]; positivity
  · rw [fejer_of_ne hω]
    have := cos_le_one (ω*t)
    exact div_nonneg (by linarith) (sq_nonneg _)

lemma fejer_le_sq (t ω : ℝ) : fejer t ω ≤ t^2 := by
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [fejer_zero]
  · rw [fejer_of_ne hω,div_le_iff₀ (by positivity)]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := ω*t)]

lemma fejer_le_inv {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) : fejer t ω ≤ 4/ω^2 := by
  rw [fejer_of_ne hω]
  exact div_le_div_of_nonneg_right (by linarith [neg_one_le_cos (ω*t)]) (sq_nonneg _)

/-- On the frequencies below the inverse time the kernel has its full size. -/
lemma fejer_lower {t ω : ℝ} (h : |ω*t| ≤ 1) : t^2/2 ≤ fejer t ω := by
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [fejer_zero]; linarith [sq_nonneg t]
  · rw [fejer_of_ne hω,le_div_iff₀ (by positivity)]
    nlinarith [one_sub_cos_ge h,sq_nonneg (ω*t)]

lemma fejer_continuous (t : ℝ) : Continuous (fejer t) := by
  unfold fejer
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

lemma fejer_norm (t ω : ℝ) : ‖fejer t ω‖ ≤ t^2 := by
  rw [Real.norm_of_nonneg (fejer_nonneg _ _)]
  exact fejer_le_sq t ω

namespace Spectrum

variable (X : Spectrum)

/-- The variance of the integrated current of momentum `k` at the time `t`. -/
def variance (k t : ℝ) : ℝ := ∫ ω, fejer t ω ∂X.I k

lemma fejer_integrable (k t : ℝ) : Integrable (fejer t) (X.I k) :=
  (integrable_const (t^2)).mono' (fejer_continuous t).aestronglyMeasurable
    (ae_of_all _ fun ω => fejer_norm t ω)

lemma variance_nonneg (k t : ℝ) : 0 ≤ X.variance k t :=
  integral_nonneg fun ω => fejer_nonneg t ω

/-- The change of the spin spectrum is the squared lattice momentum times the variance. -/
theorem departure_variance (k t : ℝ) : X.departure k t = Dk k^2/2*X.variance k t := by
  have hf : Measurable fun ω : ℝ => ENNReal.ofReal (ω^2) := by fun_prop
  have h := integral_withDensity_eq_integral_toReal_smul (μ := X.S k) hf
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fejer t)
  rw [X.ward,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul] at h
  have h₁ : ∀ ω : ℝ, (ENNReal.ofReal (ω^2)).toReal • fejer t ω = 2*(1 - cos (ω*t)) := fun ω => by
    rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,fejer_mul]
  simp only [h₁] at h
  rw [integral_const_mul] at h
  unfold departure variance
  linarith

/-- The spectral mass below the inverse time is bounded by the variance. -/
theorem mass_le_variance (k : ℝ) {t : ℝ} (ht : 0 < t) :
    t^2/2*X.currentMass k t⁻¹ ≤ X.variance k t := by
  have hm : MeasurableSet (Icc (-t⁻¹) t⁻¹) := measurableSet_Icc
  calc _ = ∫ _ in Icc (-t⁻¹) t⁻¹, t^2/2 ∂X.I k := by
        rw [setIntegral_const,smul_eq_mul,mul_comm]; rfl
    _ ≤ ∫ ω in Icc (-t⁻¹) t⁻¹, fejer t ω ∂X.I k := by
      refine setIntegral_mono_on (integrable_const _).integrableOn
        (X.fejer_integrable k t).integrableOn hm fun ω hω => fejer_lower ?_
      rw [abs_mul,abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_right (abs_le.mpr hω) ht.le).trans_eq (inv_mul_cancel₀ ht.ne')
    _ ≤ _ := setIntegral_le_integral (X.fejer_integrable k t) (ae_of_all _ fun ω => fejer_nonneg t ω)

/-- The kernel is a sum over dyadic frequencies, with a bounded remainder. -/
lemma fejer_dyadic {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : t ≤ 2^n) (ω : ℝ) :
    fejer t ω ≤ (∑ j ∈ Finset.range (n+1), 16*t^2*(1/4)^j*
      (Icc (-(2^j/t)) (2^j/t)).indicator (1 : ℝ → ℝ) ω) + 4 := by
  have hpos (j : ℕ) : 0 ≤ 16*t^2*(1/4:ℝ)^j*(Icc (-(2^j/t)) (2^j/t)).indicator (1 : ℝ → ℝ) ω :=
    mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases h : ∃ j ∈ Finset.range (n+1), |ω| ≤ 2^j/t
  · obtain ⟨j,hj⟩ : ∃ j, j = Nat.find h := ⟨_,rfl⟩
    obtain ⟨hj₁,hj₂⟩ : j ∈ Finset.range (n+1) ∧ |ω| ≤ 2^j/t := by rw [hj]; exact Nat.find_spec h
    refine le_trans ?_ (le_add_of_le_of_nonneg
      (Finset.single_le_sum (fun i _ => hpos i) hj₁) (by norm_num))
    rw [indicator_of_mem (mem_Icc.mpr (abs_le.mp hj₂)),Pi.one_apply,mul_one]
    rcases Nat.eq_zero_or_pos j with h₀ | h₀
    · rw [h₀,pow_zero,mul_one]
      exact (fejer_le_sq t ω).trans (by nlinarith [sq_nonneg t])
    · have h₁ : ¬ (j-1 ∈ Finset.range (n+1) ∧ |ω| ≤ 2^(j-1)/t) :=
        Nat.find_min h (m := j-1) (by omega)
      have h₂ : 2^(j-1)/t < |ω| := by
        by_contra h₃
        exact h₁ ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj₁; omega),
          not_lt.mp h₃⟩
      have h₃ : ω ≠ 0 := by
        rintro rfl
        rw [abs_zero] at h₂
        exact absurd h₂ (not_lt.mpr (by positivity))
      refine (fejer_le_inv h₃ t).trans ?_
      have h₄ : (2^(j-1)/t)^2 ≤ ω^2 := by
        rw [← sq_abs ω]; exact pow_le_pow_left₀ (by positivity) h₂.le 2
      rw [div_le_iff₀ (by positivity)]
      obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
      rw [Nat.add_sub_cancel] at h₄
      have h₅ : 16*t^2*(1/4:ℝ)^(i+1)*(2^i/t)^2 = 4 := by
        have : ((1/4:ℝ)^i)*(2^i)^2 = 1 := by
          rw [← pow_mul,mul_comm i 2,pow_mul,← mul_pow]; norm_num
        rw [div_pow,pow_succ]
        field_simp
        rw [one_div,inv_pow] at this
        field_simp at this
        rw [one_pow,this,pow_succ]
        ring
      calc (4:ℝ) = 16*t^2*(1/4:ℝ)^(i+1)*(2^i/t)^2 := h₅.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)
  · push Not at h
    have h₁ := h n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have h₂ : 1 ≤ 2^n/t := (one_le_div ht).mpr hn
    have h₃ : 1 < |ω| := lt_of_le_of_lt h₂ h₁
    have h₄ : ω ≠ 0 := by rintro rfl; rw [abs_zero] at h₃; linarith
    refine le_trans (fejer_le_inv h₄ t) (le_trans ?_
      (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hpos j)))
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ ω^2 := by rw [← sq_abs]; nlinarith
    linarith

/-- The variance in terms of the spectral masses at dyadic frequencies. -/
theorem variance_dyadic (k : ℝ) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : t ≤ 2^n) :
    X.variance k t ≤ (∑ j ∈ Finset.range (n+1), 16*t^2*(1/4)^j*X.currentMass k (2^j/t)) +
      4*(X.I k).real univ := by
  have hi (j : ℕ) : Integrable (fun ω => 16*t^2*(1/4:ℝ)^j*
      (Icc (-(2^j/t)) (2^j/t)).indicator (1 : ℝ → ℝ) ω) (X.I k) :=
    ((integrable_const (1:ℝ)).indicator measurableSet_Icc).const_mul _
  refine (integral_mono (X.fejer_integrable k t) ((integrable_finsetSum _ fun j _ => hi j).add
    (integrable_const (4:ℝ))) fun ω => fejer_dyadic ht hn ω).trans (le_of_eq ?_)
  rw [integral_add' (integrable_finsetSum _ fun j _ => hi j) (integrable_const _),
    integral_finsetSum _ fun j _ => hi j,integral_const,smul_eq_mul,mul_comm (_ : ℝ) 4]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,integral_indicator_one measurableSet_Icc]
  rfl

end Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Equilibrium H}

/-- The first spatial moment of the time correlation of a local vector grows at most as a power
of the time. -/
def Equilibrium.Tempered (E : Equilibrium H) (a : H) (C : ℝ) (p : ℕ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → Summable (fun x : ℤ => |(x:ℝ)| *‖⟪a,E.T x (E.U s a)⟫_ℂ‖) ∧
    ∑' x : ℤ, |(x:ℝ)| *‖⟪a,E.T x (E.U s a)⟫_ℂ‖ ≤ C*(1+s)^p

lemma ph_sub_le (k l : ℝ) (x : ℤ) : ‖ph k x - ph l x‖ ≤ |k-l| *|(x:ℝ)| := by
  have h₁ : ph k x - ph l x = ph l x*(Complex.exp (Complex.I*((-((k-l)*x):ℝ):ℂ)) - 1) := by
    unfold ph
    rw [mul_sub,mul_one,← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h₁,norm_mul,norm_ph,one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs,abs_neg,abs_mul]

lemma Equilibrium.phi_sub_le {a : H} (ha : a ∈ E.core) {C : ℝ} {p : ℕ} (h : E.Tempered a C p)
    (k l : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖E.phi a a k s - E.phi a a l s‖ ≤ |k-l| *(C*(1+s)^p) := by
  obtain ⟨h₁,h₂⟩ := h s hs
  unfold Equilibrium.phi
  rw [← (E.summable_phi ha ha k s).tsum_sub (E.summable_phi ha ha l s)]
  refine (tsum_of_norm_bounded (h₁.mul_left |k-l|).hasSum fun x => ?_).trans ?_
  · rw [← sub_mul,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ph_sub_le k l x) (norm_nonneg _)
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)

namespace Charge
variable (A : Charge E)

lemma phi_continuous (k : ℝ) : Continuous fun s => (E.phi A.j A.j k s).re := by
  have h : (fun s => (E.phi A.j A.j k s).re) = fun s => (charFun (E.μ A.j k) s).re := by
    funext s; rw [E.transform A.current]
  rw [h]
  exact Complex.continuous_re.comp continuous_charFun

/-- The variance as a double time integral of the current correlation. -/
theorem variance_phi (k t : ℝ) : A.spectrum.variance k t =
    (∫ s in (0:ℝ)..t, 2*(t-s)*(E.phi A.j A.j k s).re)/A.correlation.χ := by
  have hi : Integrable (Function.uncurry fun (s ω : ℝ) => 2*(t-s)*cos (ω*s))
      ((volume.restrict (uIoc 0 t)).prod (A.spectrum.I k)) := by
    have : IsFiniteMeasure (volume.restrict (uIoc 0 t)) := by
      rw [uIoc]; infer_instance
    refine Integrable.mono' (g := fun _ => 2*|t|) (integrable_const _)
      (by fun_prop : Continuous (Function.uncurry fun (s ω : ℝ) =>
        2*(t-s)*cos (ω*s))).aestronglyMeasurable ?_
    have hm : MeasurableSet {z : ℝ × ℝ | ‖Function.uncurry (fun (s ω : ℝ) =>
        2*(t-s)*cos (ω*s)) z‖ ≤ 2*|t|} :=
      measurableSet_le (by fun_prop : Continuous (Function.uncurry fun (s ω : ℝ) =>
        2*(t-s)*cos (ω*s))).norm.measurable measurable_const
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    refine ae_of_all _ fun ω => ?_
    change ‖2*(t-s)*cos (ω*s)‖ ≤ 2*|t|
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_two]
    have h₁ : |t-s| ≤ |t| := by
      rcases le_total 0 t with h | h
      · rw [uIoc_of_le h] at hs
        rw [abs_of_nonneg h,abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
      · rw [uIoc_of_ge h] at hs
        rw [abs_of_nonpos h,abs_of_nonpos (by linarith [hs.1])]; linarith [hs.2]
    calc _ ≤ 2*|t| *1 := by gcongr; exact abs_cos_le_one _
      _ = _ := mul_one _
  have h := intervalIntegral_integral_swap hi
  change (∫ ω, (∫ s in (0:ℝ)..t, 2*(t-s)*cos (ω*s)) ∂A.spectrum.I k) = _
  rw [← h,← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [integral_const_mul,integral_cos_eq_re_charFun,A.spectral_current,Complex.div_ofReal_re]
  ring

/-- The variance depends on the momentum in a Lipschitz way. -/
theorem variance_lipschitz {C : ℝ} {p : ℕ} (hC : 0 ≤ C) (h : E.Tempered A.j C p) (k l : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : |A.spectrum.variance k t - A.spectrum.variance l t| ≤
      |k-l| *(2*C/A.correlation.χ*(1+t)^(p+2)) := by
  have hχ := A.correlation.χ_pos
  have hc (k : ℝ) : IntervalIntegrable (fun s => 2*(t-s)*(E.phi A.j A.j k s).re) volume 0 t :=
    ((by fun_prop : Continuous fun s => 2*(t-s)).mul (A.phi_continuous k)).intervalIntegrable _ _
  rw [A.variance_phi,A.variance_phi,← sub_div,← intervalIntegral.integral_sub (hc k) (hc l),
    abs_div,abs_of_pos hχ,div_le_iff₀ hχ,← Real.norm_eq_abs]
  have hb : ∀ s ∈ uIoc 0 t, ‖2*(t-s)*(E.phi A.j A.j k s).re - 2*(t-s)*(E.phi A.j A.j l s).re‖ ≤
      2*t*(|k-l| *(C*(1+t)^p)) := by
    intro s hs
    rw [uIoc_of_le ht] at hs
    rw [← mul_sub,← Complex.sub_re,norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_two,abs_of_nonneg (by linarith [hs.2] : 0 ≤ t-s)]
    have h₁ := (Complex.abs_re_le_norm _).trans (E.phi_sub_le A.current h k l hs.1.le)
    have h₂ : (1+s)^p ≤ (1+t)^p := pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.2]) p
    have h₃ : |k-l| *(C*(1+s)^p) ≤ |k-l| *(C*(1+t)^p) := by gcongr
    exact mul_le_mul (by linarith [hs.1]) (h₁.trans h₃) (abs_nonneg _) (by positivity)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  rw [sub_zero,abs_of_nonneg ht]
  have h₄ : t*t ≤ (1+t)^2 := by nlinarith
  have h₅ : 0 ≤ |k-l| *(2*C*(1+t)^p) := by positivity
  calc _ = |k-l| *(2*C*(1+t)^p)*(t*t) := by ring
    _ ≤ |k-l| *(2*C*(1+t)^p)*(1+t)^2 := mul_le_mul_of_nonneg_left h₄ h₅
    _ = _ := by rw [pow_add]; field_simp

end Charge

end Kpz.ThermalTransport
