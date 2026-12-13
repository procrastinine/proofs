module

public import Kpz.Profile.WaveStepSum

/-!
# Charge correlations against tests with an integrable derivative

The increment identity on every interval allows the use of locally
absolutely continuous tests. Hölder's inequality controls each signed
interval and gives the final estimate in terms of the derivative alone.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

variable {c : ℤ → ℝ} {W r s : ℝ} {f g : ℝ → ℝ}

lemma pairing_bound (hrs : r.HolderConjugate s) (hf : MemLp f (ENNReal.ofReal r) volume)
    (hg : MemLp g (ENNReal.ofReal s) volume) :
    (∫ x, ‖f x * g x‖) ≤ (eLpNorm f (ENNReal.ofReal r) volume).toReal *
      (eLpNorm g (ENNReal.ofReal s) volume).toReal := by
  have hr := zero_lt_one.trans (Real.holderConjugate_iff.mp hrs).1
  have hs := zero_lt_one.trans (Real.holderConjugate_iff.mp hrs.symm).1
  simp_rw [norm_mul]
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top,hg.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hs)
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal hs.le,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  simpa only [one_div] using integral_mul_norm_le_Lp_mul_Lq hrs hf hg

lemma segment_memLp (z r : ℝ) : MemLp (segment z) (ENNReal.ofReal r) := by
  rcases le_total 0 z with h|h
  · rw [segment_nonneg h]
    exact memLp_indicator_const _ measurableSet_Ico.nullMeasurableSet _ (.inr (by simp))
  rw [segment_nonpos h]
  exact (memLp_indicator_const _ measurableSet_Ico.nullMeasurableSet _ (.inr (by simp))).neg

lemma segment_norm (hr : 0 < r) (z : ℝ) :
    (eLpNorm (segment z) (ENNReal.ofReal r) volume).toReal = |z|^r⁻¹ := by
  have hr' := ENNReal.ofReal_ne_zero_iff.mpr hr
  rcases le_total 0 z with h|h
  · rw [segment_nonneg h,eLpNorm_indicator_const measurableSet_Ico.nullMeasurableSet
      hr' ENNReal.ofReal_ne_top,eNorm_one,one_mul,← ENNReal.toReal_rpow,
      ← Measure.real,volume_real_Ico,sub_zero,max_eq_left h,abs_of_nonneg h,
      ENNReal.toReal_ofReal hr.le,one_div]
  rw [segment_nonpos h,eLpNorm_neg,eLpNorm_indicator_const measurableSet_Ico.nullMeasurableSet
    hr' ENNReal.ofReal_ne_top,eNorm_one,one_mul,← ENNReal.toReal_rpow,
    ← Measure.real,volume_real_Ico,zero_sub,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,
    ENNReal.toReal_ofReal hr.le,one_div]

lemma discrete_test (hc : HasSum c 1) (hm : Summable fun m : ℤ => |c m| * |(m:ℝ)|)
    (W : ℝ) (hrs : r.HolderConjugate s) (hg : MemLp g (ENNReal.ofReal s) volume)
    (hf : ∀ z : ℝ, (∫ x in (0:ℝ)..z, g x) = f z - f 0) :
    HasSum (fun m : ℤ => c m * f (m/W)) (f 0 + ∫ x, discrete c W x * g x) := by
  have := hrs.ennrealOfReal
  have hr := (Real.holderConjugate_iff.mp hrs).1
  have hr' := zero_lt_one.trans hr
  let F (m : ℤ) (x : ℝ) := c m * (segment (m/W) x * g x)
  let D := (eLpNorm g (ENNReal.ofReal s) volume).toReal
  have hi (m : ℤ) : Integrable (F m) := ((segment_memLp (m/W) r).integrable_mul hg).const_mul _
  have hs : Summable fun m => ∫ x, ‖F m x‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) ((hc.summable.abs.add (hm.div_const |W|)).mul_right D)
    have h := pairing_bound hrs (segment_memLp (m/W) r) hg
    rw [segment_norm hr'] at h
    have h₁ : |(m:ℝ)/W|^r⁻¹ ≤ 1 + |(m:ℝ)/W| := by
      rcases le_total |(m:ℝ)/W| 1 with hx|hx
      · exact (Real.rpow_le_one (abs_nonneg _) hx (by positivity)).trans
          (le_add_of_nonneg_right (abs_nonneg _))
      exact (Real.rpow_le_self_of_one_le hx (inv_le_one_of_one_le₀ hr.le)).trans
        (le_add_of_nonneg_left zero_le_one)
    have h₂ := h.trans (mul_le_mul_of_nonneg_right h₁ ENNReal.toReal_nonneg)
    unfold F
    simp_rw [norm_mul (c m),integral_const_mul,Real.norm_eq_abs (c m)]
    refine (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans_eq ?_
    rw [abs_div]
    dsimp only [D]
    ring
  have he := hasSum_integral_of_summable_integral_norm hi hs
  have hev : (∫ x, ∑' m, F m x) = ∫ x, discrete c W x * g x := by
    apply integral_congr_ae
    filter_upwards with x
    rw [discrete,← tsum_mul_right]
    exact tsum_congr fun _ => (mul_assoc _ _ _).symm
  rw [hev] at he
  have h0 := hc.mul_right (f 0)
  rw [one_mul] at h0
  refine (h0.add he).congr_fun fun m => ?_
  dsimp only [F]
  rw [integral_const_mul,show (fun x => segment (m/W) x * g x) =
    (fun x => segment (m/W) x • g x) from rfl,segment_test,hf]
  ring

lemma discrete_memLp_real (hc : Summable c)
    (hm : Summable fun m : ℤ => |c m| * |(m:ℝ)|) (W : ℝ) (hr : 1 ≤ r) :
    MemLp (discrete c W) (ENNReal.ofReal r) := by
  have hr' := zero_lt_one.trans_le hr
  have hi := discrete_integrable hm W
  rw [← integrable_norm_rpow_iff hi.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hr') ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr'.le]
  have hu := hi.aestronglyMeasurable
  refine (hi.norm.const_mul ((∑' m, |c m|)^(r-1))).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖discrete c W x‖^r)]
  have he : ‖discrete c W x‖^r = ‖discrete c W x‖^(r-1) * ‖discrete c W x‖ := by
    nth_rw 3 [← Real.rpow_one ‖discrete c W x‖]
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (sub_nonneg.mpr hr) zero_le_one,
      sub_add_cancel]
  rw [he]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _)
    (discrete_bound hc W x) (sub_nonneg.mpr hr)) (norm_nonneg _)

theorem discrete_test_error (hc : HasSum c 1)
    (hm : Summable fun m : ℤ => |c m| * |(m:ℝ)|)
    (W : ℝ) (hrs : r.HolderConjugate s) (hg : MemLp g (ENNReal.ofReal s) volume)
    (hf : ∀ z : ℝ, (∫ x in (0:ℝ)..z, g x) = f z - f 0)
    {T : ℝ → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hb : eLpNorm (discrete c W - T) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal E) :
    Summable (fun m : ℤ => c m * f (m/W)) ∧
    |(∑' m : ℤ, c m * f (m/W)) - f 0 - ∫ x, T x * g x| ≤
      E * (eLpNorm g (ENNReal.ofReal s) volume).toReal := by
  have := hrs.ennrealOfReal
  have hi := discrete_memLp_real hc.summable hm W (Real.holderConjugate_iff.mp hrs).1.le
  have he : MemLp (discrete c W - T) (ENNReal.ofReal r) volume :=
    hb.trans_lt ENNReal.ofReal_lt_top
  have hT' : MemLp T (ENNReal.ofReal r) volume := by
    simpa only [sub_sub_cancel] using hi.sub he
  have hsum := discrete_test hc hm W hrs hg hf
  refine ⟨hsum.summable,?_⟩
  have hi₁ : Integrable (fun x => discrete c W x * g x) := hi.integrable_mul hg
  have hi₂ : Integrable (fun x => T x * g x) := hT'.integrable_mul hg
  rw [hsum.tsum_eq,add_sub_cancel_left,← integral_sub hi₁ hi₂]
  simp_rw [← sub_mul]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((pairing_bound hrs he hg).trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hE)

end Kpz.Profile.Step
