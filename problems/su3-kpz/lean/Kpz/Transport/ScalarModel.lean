import Kpz.Transport.ScalarNormalization

/-! # The small-wavevector scalar countermodel -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Kpz.Transport.Scalar

def logScale (k : ℝ) := -Real.log (Dk k)
def xAt (k : ℝ) := rootD (logScale k)
def yAt (k : ℝ) := rootL (logScale k)
def currentAt (k : ℝ) : Measure ℝ := if k = 0 then zeroCurrent else I (xAt k) (yAt k)
def chargeAt (k : ℝ) : Measure ℝ := if k = 0 then Measure.dirac 0 else S (xAt k) (yAt k)

lemma Dk_tendsto_pos : Tendsto Dk (𝓝[≠] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Dk 0 = 0 := by simp [Dk]
    have ht : Tendsto Dk (𝓝 0) (𝓝 (Dk 0)) := Dk_continuous.continuousAt
    rw [h] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  · have hn : ∀ᶠ k : ℝ in 𝓝[≠] 0, |k| < 1 := by
      exact (continuous_abs.continuousAt.eventually_lt_const (by norm_num : |(0:ℝ)| < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hn,self_mem_nhdsWithin] with k hk hne
    have ha : 0 < |k| := abs_pos.mpr hne
    have hg := Dk_ge k (by linarith)
    have h2 : |k| ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) (show 0 ≤ |k| + 1 by positivity)]
    change 0 < Dk k
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h2)]

lemma logScale_tendsto : Tendsto logScale (𝓝[≠] 0) atTop :=
  tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp Dk_tendsto_pos)

lemma parameters_at : ∀ᶠ k in 𝓝[≠] 0, Parameters (xAt k) (yAt k) :=
  logScale_tendsto.eventually eventually_parameters

lemma xAt_six {k : ℝ} (hk : 0 < Dk k) : xAt k ^ 6 = Dk k := by
  rw [xAt,rootD_six, logScale, neg_neg, Real.exp_log hk]

lemma xAt_nine {k : ℝ} (hk : 0 < Dk k) : xAt k ^ 9 = (Dk k) ^ (3/2 : ℝ) := by
  rw [← xAt_six hk, ← Real.rpow_natCast_mul (show 0 ≤ xAt k from (rootD_pos _).le)]
  norm_num

lemma currentAt_zero : currentAt 0 = zeroCurrent := by simp [currentAt]
lemma chargeAt_zero : chargeAt 0 = Measure.dirac 0 := by simp [chargeAt]

theorem norm_ward_at :
    ∀ᶠ k in 𝓝[≠] 0, currentAt k univ = 2 ∧ chargeAt k univ = 1 ∧
      currentAt k {0} = 0 ∧ (chargeAt k).withDensity (fun ω => ENNReal.ofReal (ω^2))
        = ENNReal.ofReal ((Dk k)^2) • currentAt k := by
  filter_upwards [parameters_at, self_mem_nhdsWithin, Dk_tendsto_pos.eventually self_mem_nhdsWithin]
    with k hp hne hd
  have hk : k ≠ 0 := hne
  simp only [chargeAt,currentAt,if_neg hk,← xAt_six hd]
  exact ⟨I_univ hp,S_univ hp,current_no_atom hp,model_ward hp⟩

theorem no_fixed_window {θ A : ℝ} (hθ : 0 < θ) :
    ∀ᶠ k in 𝓝[≠] 0, chargeAt k (window ((Dk k) ^ (3/2 : ℝ)) θ A) = 0 := by
  filter_upwards [parameters_at, self_mem_nhdsWithin, Dk_tendsto_pos.eventually self_mem_nhdsWithin,
    logScale_tendsto.eventually_gt_atTop (1/θ),logScale_tendsto.eventually_gt_atTop A,
    logScale_tendsto.eventually_ge_atTop 1] with k hp hk hd h₁ h₂ h₃
  have he := rootL_cube (by linarith : 0 ≤ logScale k)
  have hL : yAt k ^ 3 = logScale k := he
  rw [chargeAt, if_neg (show k ≠ 0 from hk), ← xAt_nine hd]
  apply scale_gap (by positivity [hp.x_pos]) (by linarith)
    ((div_lt_iff₀ (by positivity [hp.y_pos])).mpr (by nlinarith [(div_lt_iff₀ hθ).mp h₁]))
    (by linarith) hp.cut_le

end Kpz.Transport.Scalar
