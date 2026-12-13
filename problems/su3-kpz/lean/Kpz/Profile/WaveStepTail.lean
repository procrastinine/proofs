module

public import Kpz.Profile.WaveStepSinc
public import Kpz.Profile.WaveStepDerivative

/-!
# Local uniformity of the oscillatory remainder

After the elementary sine integral is removed, the two remaining
phases have derivatives bounded away from zero on sufficiently far
tails, uniformly for z in a compact set. The resulting remainder is
continuous even at z = 0.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

variable {z a b : ℝ}

def carrier (z p : ℝ) := z * sinc (z*p)

lemma carrier_eq (z : ℝ) {p : ℝ} (hp : p ≠ 0) : carrier z p = sin (z*p)/p := by
  by_cases hz : z = 0
  · simp [carrier,hz]
  rw [carrier,Real.sinc_of_ne_zero (mul_ne_zero hz hp)]
  field_simp

lemma carrier_abs (z p : ℝ) : |carrier z p| ≤ |z| := by
  rw [carrier,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one _)

lemma carrier_continuous : Continuous (Function.uncurry carrier) := by
  unfold Function.uncurry carrier
  exact continuous_fst.mul (continuous_sinc.comp (continuous_fst.mul continuous_snd))

lemma carrier_neg (z p : ℝ) : carrier (-z) p = -carrier z p := by
  rw [carrier,carrier,neg_mul z p,Real.sinc_neg,neg_mul]

def mix (z p : ℝ) := carrier z p * cos (p^(3/2:ℝ))

def mixedIntegral (R z : ℝ) := ∫ p in (0:ℝ)..R, mix z p

def mixedLimit (z : ℝ) := limUnder atTop (fun R => mixedIntegral R z)

lemma mix_continuous : Continuous (Function.uncurry mix) :=
  carrier_continuous.mul (by fun_prop (disch := norm_num))

lemma mix_integrable (z a b : ℝ) : IntervalIntegrable (mix z) volume a b :=
  (mix_continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

lemma mixedIntegral_continuous (R : ℝ) : Continuous (mixedIntegral R) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' mix_continuous 0 R

lemma oscillatory_integrable (s z : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (oscillatory s z) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hp : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx => (ha.trans_le hx.1).ne'
  unfold oscillatory phase
  fun_prop (disch := first | exact hp | norm_num)

lemma mix_difference (z : ℝ) {p : ℝ} (hp : 0 < p) :
    mix z p = (oscillatory 1 z p - oscillatory 1 (-z) p)/2 := by
  rw [mix,carrier_eq z hp.ne',oscillatory,oscillatory,phase,phase,neg_mul,
    ← sub_eq_add_neg,Real.sin_add,Real.sin_sub,Real.rpow_neg_one]
  ring

lemma oscillatory_tail (ha : (|z|+1)^2 ≤ a) (hab : a ≤ b) :
    |∫ p in a..b, oscillatory 1 z p| ≤ 5/a := by
  have h₀ := (show 0 < (|z|+1)^2 by positivity).trans_le ha
  have hv (p : ℝ) (hp : p ∈ Icc a b) : 1 ≤ |slope z p| := by
    have h₁ := (Real.le_sqrt (by positivity : 0 ≤ |z|+1) (h₀.trans_le hp.1).le).mpr (ha.trans hp.1)
    refine le_trans ?_ (le_abs_self _)
    unfold slope
    linarith [neg_le_abs z,sqrt_nonneg p]
  simpa only [Real.rpow_neg_one,inv_one,mul_one,div_eq_mul_inv] using
    oscillatory_bound zero_le_one h₀ hab zero_lt_one z hv

lemma mixed_tail (ha : (|z|+1)^2 ≤ a) (hab : a ≤ b) :
    dist (mixedIntegral b z) (mixedIntegral a z) ≤ 5/a := by
  have h₀ := (show 0 < (|z|+1)^2 by positivity).trans_le ha
  have h₁ := oscillatory_tail ha hab
  have h₂ := oscillatory_tail (z := -z) (by rwa [abs_neg]) hab
  have he : (∫ p in a..b, mix z p) =
      ∫ p in a..b, (oscillatory 1 z p - oscillatory 1 (-z) p)/2 := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hab]
    exact fun _ hx => mix_difference z (h₀.trans_le hx.1)
  rw [Real.dist_eq,mixedIntegral,mixedIntegral,intervalIntegral.integral_interval_sub_left
    (mix_integrable _ _ _) (mix_integrable _ _ _),he,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (oscillatory_integrable _ _ h₀ hab)
      (oscillatory_integrable _ _ h₀ hab),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ h₂))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma mixed_uniform (A : ℝ) : TendstoUniformlyOn mixedIntegral mixedLimit atTop (Icc (-A) A) := by
  have hc : UniformCauchySeqOn mixedIntegral atTop (Icc (-A) A) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let N := max ((A+1)^2) (5/ε+1)
    have hle (a b z : ℝ) (ha : N ≤ a) (hab : a ≤ b) (hz : z ∈ Icc (-A) A) :
        dist (mixedIntegral b z) (mixedIntegral a z) < ε := by
      have h₁ : (|z|+1)^2 ≤ a := (pow_le_pow_left₀ (by positivity)
        (add_le_add_left (abs_le.mpr hz) 1) 2).trans ((le_max_left _ _).trans ha)
      have h₂ : 5/ε + 1 ≤ a := (le_max_right _ _).trans ha
      have h₃ : 0 < a := (by positivity : 0 < 5/ε+1).trans_le h₂
      refine (mixed_tail h₁ hab).trans_lt ?_
      rw [div_lt_iff₀ h₃,mul_comm,← div_lt_iff₀ hε]
      linarith
    refine ⟨N,fun m hm n hn z hz => ?_⟩
    rcases le_total n m with h|h
    · exact hle n m z hn h hz
    rw [dist_comm]
    exact hle m n z hm h hz
  exact hc.tendstoUniformlyOn_of_tendsto fun _ hx =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc.cauchySeq hx))

theorem mixed_tendsto (z : ℝ) :
    Tendsto (fun R => mixedIntegral R z) atTop (𝓝 (mixedLimit z)) :=
  (mixed_uniform |z|).tendsto_at (abs_le.mp le_rfl)

theorem mixed_continuous : Continuous mixedLimit := by
  rw [continuous_iff_continuousAt]
  intro z
  have hz : -(|z|+1) < z ∧ z < |z|+1 := abs_lt.mp (by linarith)
  have hc := (mixed_uniform (|z|+1)).continuousOn
    (Frequently.of_forall fun R => (mixedIntegral_continuous R).continuousOn)
  exact hc.continuousAt (Icc_mem_nhds hz.1 hz.2)

lemma mixed_zero : mixedLimit 0 = 0 := by
  have he (R : ℝ) : mixedIntegral R 0 = 0 := by simp [mixedIntegral,mix,carrier]
  exact tendsto_nhds_unique (mixed_tendsto 0)
    (tendsto_const_nhds.congr' (.of_forall fun R => (he R).symm))

end Kpz.Profile.Step
