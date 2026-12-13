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

def signal (q : Matrix (Fin d) (Fin d) ℂ) (k t : ℝ) : ℝ :=
  (∫ w, kernT t w ∂Ik q k) / 2

lemma measurable_signal (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) :
    Measurable (signal q k) := by
  have hm : Measurable (Function.uncurry kernT) := by
    unfold Function.uncurry kernT
    exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      (by fun_prop) (by fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.div_const _

lemma signal_even (q : Matrix (Fin d) (Fin d) ℂ) (k t : ℝ) :
    signal q k |t| = signal q k t := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  simp [signal,kernT,abs_of_nonpos ht]

lemma signal_nonneg (q : Matrix (Fin d) (Fin d) ℂ) (k t : ℝ) : 0 ≤ signal q k t :=
  div_nonneg (integral_nonneg (kernT_nonneg t)) (by norm_num)

lemma signal_le (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (k t : ℝ) :
    signal q k t ≤ t^2 := by
  unfold signal
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (integral_mono (Optical.finite_kernel _) (integrable_const (t^2)) (kernT_le _)).trans_eq ?_
  rw [integral_const,smul_eq_mul,Measure.real,Ik_univ hH h0 ht]
  norm_num
  ring

lemma signal_current {C : ℝ} (hu : CurrentUpper q C) (hc : 0 ≤ C)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (k t : ℝ) (ht' : 0 < t) :
    signal q k t ≤ 2*(3*C+2)*t^(4/3:ℝ) := by
  rcases le_total 1 t with hs|hs
  · unfold signal
    linarith [hu.growth hc hH h0 ht k hs]
  refine (signal_le hH h0 ht k t).trans ?_
  rw [← Real.rpow_two]
  exact (Real.rpow_le_rpow_of_exponent_ge ht' hs (by norm_num : (4/3:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_left (by positivity) (by linarith))

lemma signal_integral (q : Matrix (Fin d) (Fin d) ℂ) (k t : ℝ) (ht : 0 ≤ t) :
    signal q k t = ∫ u in (0:ℝ)..t, (t-u)*(charFun (Ik q k) u).re := by
  rw [signal,integral_kernT_eq_triangular _ _ ht,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem signal_lipschitz (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (k j t : ℝ) :
    |signal q k t - signal q j t| ≤ 8*|k-j| * |t|^3 := by
  let T := |t|
  have hT : 0 ≤ T := abs_nonneg t
  let f (k u : ℝ) := (T-u)*(charFun (Ik q k) u).re
  have hf (k : ℝ) : Continuous (f k) := (continuous_const.sub continuous_id).mul
    (Complex.continuous_re.comp continuous_charFun)
  rw [← signal_even q k t,← signal_even q j t,signal_integral q k T hT,
    signal_integral q j T hT,←intervalIntegral.integral_sub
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
    departure q k t = Dk k^2 * signal q k t := by
  rw [departure_triangular hd hH h0 ht k t ht',signal_integral q k t ht']

/-- The cosine moment of the charge measure after division by the
lattice dispersion. -/
theorem signal_moment (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {k p : ℝ} (hk : 0 < Dk k) (hp : 0 < p) (hp₂ : p < 2) :
    IntegrableOn (fun t => signal q k t * weight p t) (Ioi 0) ∧
    (∫ t in Ioi 0, signal q k t * weight p t) =
      momentNormalizer p * (freqMoment (Sk q k) p / Dk k^2) := by
  obtain ⟨_,_,hc⟩ := exists_concrete_chain hd
  obtain ⟨X,_,hs,hct⟩ := hc q hH h0 ht
  obtain ⟨hi,he⟩ := departure_time_moment X.toL hp hp₂ k
  have hf : (fun t => signal q k t * weight p t) =ᵐ[volume.restrict (Ioi 0)]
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

end Frequency
end Kpz.Profile
