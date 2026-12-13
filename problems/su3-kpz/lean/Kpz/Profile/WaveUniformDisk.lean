module

public import Kpz.Profile.WaveUniformEnergy

/-!
# Angular comparison from the two flags

We integrate the drift of each signed product together with the
root mean square changes of coordinates. The number of blocks is
chosen separately at each point of the semicircle.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {n H R x M : ℝ} {w : Weights}

/-- The angular input keeps separate the cut identity, in the form of
the disk inequality, and the two changes of coordinates. Here U is
the root mean square logarithmic stretch at angle θ. -/
def DiskLaw (D : Cut Ω) (n : ℝ) : Prop :=
  ∀ H R b x, Geometry R H x → H ≤ 1/10^9 → ∀ w : Weights, w.valid →
    (∀ θ ∈ Icc (0:ℝ) π, w.count R H x θ ≤ n/100) →
    ∀ ε : ℝ, 0 < ε → ∃ U : ℝ → ℝ, IntervalIntegrable (fun θ => U θ * sin θ) volume 0 π ∧
      (∀ θ ∈ Icc (0:ℝ) π,
        controls (w.count R H x θ) (U θ - |w.offset R H x θ|)) ∧
      lpNorm (1-w.combination D b H x) 2 D.ν - ε ≤
        2/(π*√(1-(n^2)⁻¹)*R) * ∫ θ in (0:ℝ)..π, U θ * sin θ

lemma normalization (hn : Large n) : 0 < 2/(π*√(1-(n^2)⁻¹)) ∧ 2/(π*√(1-(n^2)⁻¹)) ≤ 0.637 := by
  have hh := hn.power 3 (a:=1) (by norm_num) (by norm_num)
  rw [Real.rpow_one] at hh
  have hi := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hh 2)
  rw [one_div (n^2)] at hi
  have hp : 0.99999 ≤ √(1-(n^2)⁻¹) := Real.le_sqrt_of_sq_le (by linarith only [hi])
  have hs : 0 < √(1-(n^2)⁻¹) := by linarith only [hp]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [mul_le_mul pi_gt_d4.le hp (by norm_num) pi_pos.le]

lemma Geometry.dominates (hg : Geometry R H x) (hw : w.valid) (hm : 21*R^2/H*w.mass ≤ M)
    (U : ℝ → ℝ)
    (hc : ∀ θ ∈ Icc (0:ℝ) π, controls (w.count R H x θ) (U θ - |w.offset R H x θ|)) :
    ∀ θ ∈ Icc (0:ℝ) π, U θ * sin θ ≤
      R^3 * |w.signed (x/R) (H*R) θ| + (log M + 16)*sin θ := by
  have hr := hg.radius
  intro θ hθ
  have hs := sin_nonneg_of_mem_Icc hθ
  obtain ⟨hl,hu⟩ := hg.count θ hw
  have hh := (hc θ hθ).bound hl
  have hlog := Real.log_le_log (zero_lt_one.trans_le hl) (hu.trans hm)
  have he : |w.offset R H x θ| * sin θ = R^3 * |w.signed (x/R) (H*R) θ| := by
    simpa only [abs_mul,abs_of_nonneg hs,abs_of_nonneg (pow_nonneg hr.le 3)] using
      congrArg abs (hg.offset θ hw)
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right hh hs, mul_le_mul_of_nonneg_right hlog hs]

lemma Geometry.integral (hg : Geometry R H x) (hw : w.valid) (hm : 21*R^2/H*w.mass ≤ M)
    (U : ℝ → ℝ) (hi : IntervalIntegrable (fun θ => U θ*sin θ) volume 0 π)
    (hc : ∀ θ ∈ Icc (0:ℝ) π, controls (w.count R H x θ) (U θ - |w.offset R H x θ|)) :
    (∫ θ in (0:ℝ)..π, U θ * sin θ) ≤
      R^3 * (∫ θ in (0:ℝ)..π, |w.signed (x/R) (H*R) θ|) + (log M + 16)*2 := by
  have hr := hg.radius
  have h₁ : Continuous (fun θ => R^3 * |w.signed (x/R) (H*R) θ|) :=
    continuous_const.mul (Weights.continuous hw ⟨mul_nonneg hg.step.le hr.le,hg.small⟩ _).abs
  have h₂ : Continuous (fun θ => (log M + 16)*sin θ) := by fun_prop
  have hk : IntervalIntegrable (fun θ => R^3 * |w.signed (x/R) (H*R) θ| + (log M + 16)*sin θ)
      volume (0:ℝ) π := (h₁.add h₂).intervalIntegrable _ _
  refine (intervalIntegral.integral_mono_on pi_pos.le hi hk (hg.dominates hw hm U hc)).trans_eq ?_
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_sin,
    cos_zero,cos_pi]
  ring

theorem DiskLaw.estimate (h : DiskLaw D n) (hn : Large n) : Law D n := by
  intro H R M b x hH hH' hr hR hm hx w hw ha
  have hg : Geometry R H x := ⟨hr,hH,hR,hx⟩
  have h₀ := hg.radius
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [← sub_le_iff_le_add]
  obtain ⟨U,hi,hc,hu⟩ := h H R b x hg hH' _ hw (fun θ _ =>
    ((hg.count θ hw).2.trans ha).trans hm) ε hε
  have hh := hg.integral hw ha U hi hc
  have hl := Real.log_nonneg ((hg.count 0 hw).1.trans ((hg.count 0 hw).2.trans ha))
  have ht := Weights.drift_estimate hw ⟨mul_nonneg hH.le h₀.le, hR⟩ hg.ratio
  have hp : 0 ≤ ∫ θ in (0:ℝ)..π, |w.signed (x/R) (H*R) θ| :=
    intervalIntegral.integral_nonneg pi_pos.le (fun _ _ => abs_nonneg _)
  have hnorm := normalization hn
  rw [← div_div] at hu
  refine hu.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hh (div_nonneg hnorm.1.le h₀.le)
  refine h₁.trans ?_
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnorm.2 h₀.le)
    (by positivity)).trans ?_
  field_simp
  rw [mul_comm H R] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ R^3),hl]

end Kpz.Profile.UniformColour.Certificate.Angular
