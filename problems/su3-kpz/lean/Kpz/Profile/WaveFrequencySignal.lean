import Kpz.Profile.WaveFrequencyFraction
import Kpz.Profile.ScatterOpticalWave
import Kpz.Profile.SharpGrowth
import Kpz.Transport.MomentumFiberContinuity

/-!
# The integrated current and its momentum modulus

The time kernel is the triangular average of the current
characteristic function. The fibre momentum estimate therefore
controls its variation at each time, with a bound cubic in time.
Unlike the charge departure divided by the lattice dispersion,
this integral also specifies the value at zero momentum.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

/-- Half the variance of the integrated current whose spectral measure is `μ`. -/
def signal (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (∫ w, kernT t w ∂μ) / 2

lemma measurable_signal (μ : Measure ℝ) [SFinite μ] : Measurable (signal μ) := by
  have hm : Measurable (Function.uncurry kernT) := by
    unfold Function.uncurry kernT
    exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      (by fun_prop) (by fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.div_const _

lemma signal_even (μ : Measure ℝ) (t : ℝ) : signal μ |t| = signal μ t := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  simp [signal,kernT,abs_of_nonpos ht]

lemma signal_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ signal μ t :=
  div_nonneg (integral_nonneg (kernT_nonneg t)) (by norm_num)

lemma signal_mass (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    signal μ t ≤ μ.real univ/2*t^2 := by
  unfold signal
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (integral_mono (Optical.finite_kernel _) (integrable_const (t^2)) (kernT_le _)).trans_eq ?_
  rw [integral_const,smul_eq_mul]
  ring

lemma signal_le (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (k t : ℝ) :
    signal (Ik q k) t ≤ t^2 := by
  refine (signal_mass _ t).trans_eq ?_
  rw [Measure.real,Ik_univ hH h0 ht]
  norm_num

lemma signal_current {C : ℝ} (hu : CurrentUpper q C) (hc : 0 ≤ C)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (k t : ℝ) (ht' : 0 < t) :
    signal (Ik q k) t ≤ 2*(3*C+2)*t^(4/3:ℝ) := by
  rcases le_total 1 t with hs|hs
  · unfold signal
    linarith [hu.growth hc hH h0 ht k hs]
  refine (signal_le hH h0 ht k t).trans ?_
  rw [← Real.rpow_two]
  exact (Real.rpow_le_rpow_of_exponent_ge ht' hs (by norm_num : (4/3:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_left (by positivity) (by linarith))

lemma signal_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) (ht : 0 ≤ t) :
    signal μ t = ∫ u in (0:ℝ)..t, (t-u)*(charFun μ u).re := by
  rw [signal,integral_kernT_eq_triangular _ _ ht,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem signal_lipschitz (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (k j t : ℝ) :
    |signal (Ik q k) t - signal (Ik q j) t| ≤ 8*|k-j| * |t|^3 := by
  let T := |t|
  have hT : 0 ≤ T := abs_nonneg t
  let f (k u : ℝ) := (T-u)*(charFun (Ik q k) u).re
  have hf (k : ℝ) : Continuous (f k) := (continuous_const.sub continuous_id).mul
    (Complex.continuous_re.comp continuous_charFun)
  rw [← signal_even (Ik q k) t,← signal_even (Ik q j) t,signal_integral (Ik q k) T hT,
    signal_integral (Ik q j) T hT,←intervalIntegral.integral_sub
      ((hf k).intervalIntegrable ..) ((hf j).intervalIntegrable ..)]
  refine (intervalIntegral.abs_integral_le_integral_abs hT).trans
    (le_trans (intervalIntegral.integral_mono_on hT
      (((hf k).sub (hf j)).abs.intervalIntegrable ..)
      (intervalIntegrable_const (c := 8*|k-j| * T^2)) ?_) ?_)
  · intro u hu
    change |(T-u)*(charFun (Ik q k) u).re - (T-u)*(charFun (Ik q j) u).re| ≤ _
    rw [← mul_sub,← Complex.sub_re,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.2)]
    have he := (Complex.abs_re_le_norm _).trans (current_charFun_lipschitz hH h0 ht k j u)
    rw [abs_of_nonneg hu.1] at he
    refine (mul_le_mul (sub_le_self T hu.1) he (by positivity) hT).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left hu.2 (by norm_num : (0:ℝ) ≤ 8)) (Kpz.Dk_le_abs _)
      (Kpz.Dk_nonneg _) (by positivity)) hT).trans_eq ?_
    ring
  rw [intervalIntegral.integral_const,smul_eq_mul]
  unfold T
  exact le_of_eq (by ring)

lemma departure_signal (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (k t : ℝ) (ht' : 0 ≤ t) :
    departure q k t = Dk k^2 * signal (Ik q k) t := by
  rw [departure_triangular hd hH h0 ht k t ht',signal_integral (Ik q k) t ht']

/-- The cosine moment of the charge measure after division by the
lattice dispersion. -/
theorem signal_moment (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {k p : ℝ} (hk : 0 < Dk k) (hp : 0 < p) (hp₂ : p < 2) :
    IntegrableOn (fun t => signal (Ik q k) t * weight p t) (Ioi 0) ∧
    (∫ t in Ioi 0, signal (Ik q k) t * weight p t) =
      momentNormalizer p * (freqMoment (Sk q k) p / Dk k^2) := by
  obtain ⟨_,_,hc⟩ := exists_concrete_chain hd
  obtain ⟨X,_,hs,hct⟩ := hc q hH h0 ht
  obtain ⟨hi,he⟩ := departure_time_moment X.toL hp hp₂ k
  have hf : (fun t => signal (Ik q k) t * weight p t) =ᵐ[volume.restrict (Ioi 0)]
      fun t => chainDeparture X.toL k t * weight p t / Dk k^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    have hh : chainDeparture X.toL k t = departure q k t := by
      change 1-Ckt X k t = _
      rw [Ckt,hct]
      rfl
    rw [hh,departure_signal hd hH h0 ht k t (le_of_lt ht')]
    field_simp
  refine ⟨(hi.div_const _).congr hf.symm,?_⟩
  rw [integral_congr_ae hf,integral_div,he]
  change momentNormalizer p * freqMoment (X.S k) p / Dk k^2 = _
  rw [hs,mul_div_assoc]

/-- Measures that have all even moments and whose signal grows at most like the power `4/3` of the
time. The bounds are named so that they can be uniform in a family. -/
structure CriticalGrowth (μ : Measure ℝ) (M : ℕ → ℝ) (C : ℝ) : Prop where
  finite : IsFiniteMeasure μ
  even : ∀ n, Integrable (fun w : ℝ => |w|^(2*n)) μ
  moment : ∀ n, ∫ w, |w|^(2*n) ∂μ ≤ M n
  growth : ∀ t : ℝ, 0 < t → signal μ t ≤ C*t^(4/3:ℝ)

/-- Such a measure has no atom at the frequency zero. -/
lemma CriticalGrowth.zero {μ : Measure ℝ} {M : ℕ → ℝ} {C : ℝ} (h : CriticalGrowth μ M C) :
    ∀ᵐ w ∂μ, w ≠ 0 := by
  have := h.finite
  have h₁ (t : ℝ) (ht : 0 < t) : μ.real {0} ≤ 2*C*t^(-(2/3:ℝ)) := by
    have h₂ : t^2*μ.real {0} ≤ 2*signal μ t := by
      have h₃ := setIntegral_le_integral (s := {0}) (Optical.finite_kernel (μ := μ) t)
        (ae_of_all _ (kernT_nonneg t))
      rw [integral_singleton,kernT,ite_eq_left rfl,smul_eq_mul] at h₃
      unfold signal
      linarith
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (h.growth t ht) (by norm_num : (0:ℝ) ≤ 2))
    have h₄ : t^(4/3:ℝ) = t^2*t^(-(2/3:ℝ)) := by
      rw [← Real.rpow_two,← Real.rpow_add ht]; norm_num
    rw [h₄] at h₃
    exact le_of_mul_le_mul_left (h₃.trans_eq (by ring)) (by positivity : 0 < t^2)
  have h₂ : Tendsto (fun t : ℝ => 2*C*t^(-(2/3:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).const_mul (2*C)
  have h₃ : μ.real {0} ≤ 0 :=
    ge_of_tendsto h₂ ((eventually_gt_atTop 0).mono fun t ht => h₁ t ht)
  have h₄ : μ {0} = 0 := (measureReal_eq_zero_iff).mp (le_antisymm h₃ measureReal_nonneg)
  exact measure_eq_zero_iff_ae_notMem.mp h₄

/-- The current spectra of the exchange chain satisfy these bounds uniformly in the momentum. -/
lemma current_growth {C : ℝ} (hu : CurrentUpper q C) (hc : 0 ≤ C) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ M : ℕ → ℝ, ∀ k : ℝ, CriticalGrowth (Ik q k) M (2*(3*C+2)) := by
  choose A hA using fun n : ℕ => current_power_bound hd (by
    have : (0:ℝ) ≤ ↑(2*n:ℕ) := by positivity
    linarith : -(2/3:ℝ) < ↑(2*n:ℕ))
  refine ⟨A,fun k => ⟨inferInstance,fun n => ?_,fun n => ?_,fun t hT => signal_current hu hc hH h0 ht k t hT⟩⟩
  · have h := (hA n q hH h0 ht k).1
    simpa only [Real.rpow_natCast] using h
  · have h := (hA n q hH h0 ht k).2
    simpa only [Real.rpow_natCast] using h

end Frequency
end Kpz.Profile
