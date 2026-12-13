module

public import Kpz.Profile.WaveUniformBands

/-!
# Taking the supremum over small steps

Because the initial logarithm is at least seven times the logarithm
of two, the integrated error at successive widths decreases at least
as fast as a geometric series of ratio three quarters.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

open MeasureTheory
open scoped ENNReal

namespace Clock

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d h M e a : ℝ}

private lemma majorize {ν : Measure Ω} {f : ℕ → Ω → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hi : ∀ n, Integrable (f n) ν) (hf : ∀ n y, 0 ≤ f n y)
    (hb : ∀ n, (∫ y, f n y ∂ν) ≤ A*(3/4:ℝ)^n) :
    ∃ E : Ω → ℝ, Integrable E ν ∧ (∀ y, 0 ≤ E y) ∧ (∀ᵐ y ∂ν, ∀ n, f n y ≤ E y) ∧
      (∫ y, E y ∂ν) ≤ 4*A := by
  let u (n : ℕ) (y : Ω) := ENNReal.ofReal (f n y)
  let G (y : Ω) := ∑' n, u n y
  have hm (n) : AEMeasurable (u n) ν := (hi n).aemeasurable.ennreal_ofReal
  have hm' : AEMeasurable G ν := AEMeasurable.tsum hm
  have hs := (hasSum_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_left A
  have he : ∫⁻ y, G y ∂ν ≤ ENNReal.ofReal (4*A) := by
    unfold G
    rw [lintegral_tsum hm]
    have hsum := hs.tsum_eq
    rw [show A*((1:ℝ)-3/4)⁻¹ = 4*A by ring] at hsum
    rw [← hsum,ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
    refine tsum_le_tsum fun n => ?_
    unfold u
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hf n))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hfin := (he.trans_lt ENNReal.ofReal_lt_top).ne
  have hae := ae_lt_top' hm' hfin
  refine ⟨fun y => (G y).toReal,integrable_toReal_of_lintegral_ne_top hm' hfin,
    fun _ => ENNReal.toReal_nonneg,?_,?_⟩
  · filter_upwards [hae] with y hy
    intro n
    have hn := ENNReal.toReal_mono hy.ne (show u n y ≤ G y from le_tsum (fun m => u m y) n)
    unfold u at hn
    rwa [ENNReal.toReal_ofReal (hf _ _)] at hn
  · rw [integral_toReal hm' hae]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal (by positivity))

def width (h : ℝ) (n : ℕ) := h*(1/2:ℝ)^n

lemma width_bounds (hh : 0 < h) (n : ℕ) :
    0 < width h n ∧ width h n ≤ h := by
  unfold width
  exact ⟨by positivity,mul_le_of_le_one_right hh.le (pow_le_one₀ (by norm_num) (by norm_num))⟩

lemma envelope (hh : 0 < h) (ha : 0 < a) (ha' : a ≤ h) :
    ∃ n, a ∈ Icc (width h n/2) (width h n) := by
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one (div_pos ha hh)
    ((div_le_one hh).mpr ha') (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [pow_succ,lt_div_iff₀ hh] at h₁
  rw [div_le_iff₀ hh] at h₂
  unfold width
  exact ⟨n,by linarith only [h₁],by linarith only [h₂]⟩

lemma log_lower (hd : 2 ≤ d) (he : 0 < e) (he' : e ≤ 1) :
    1 ≤ log (2*d/e) := by
  have hp : 0 < d := by linarith only [hd]
  have h₁ : (2:ℝ)^2 ≤ 2*d/e := (le_div_iff₀ he).mpr (by linarith only [he',hd])
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<2^2) h₁
  rw [Real.log_pow,Nat.cast_ofNat] at h₂
  linarith only [Real.log_two_gt_d9,h₂]

lemma log_halving (hd : 2 ≤ d) (hu : h ≤ 1/(16*d))
    (he : 0 < e) (hh : e ≤ h) :
    log (2*d/(e/2))^3 ≤ 3/2 * log (2*d/e)^3 := by
  have hp : 0 < d := by linarith only [hd]
  have h₀ := (le_div_iff₀ (by positivity : 0 < 16*d)).mp (hh.trans hu)
  have h₁ : (2:ℝ)^7 ≤ 2*d/e := (le_div_iff₀ he).mpr (by
    nlinarith only [h₀,hd,mul_le_mul_of_nonneg_right hd he.le])
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<2^7) h₁
  rw [Real.log_pow,Nat.cast_ofNat] at h₂
  rw [show (2*d/(e/2)) = 2*(2*d/e) by field_simp,Real.log_mul (by norm_num) (by positivity)]
  have h₃ : 0 ≤ log (2*d/e) := by linarith only [h₂, Real.log_two_gt_d9]
  have h₄ : log 2 + log (2*d/e) ≤ (8/7)*log (2*d/e) := by linarith only [h₂]
  refine (pow_le_pow_left₀ (add_nonneg (Real.log_nonneg (by norm_num)) h₃) h₄ 3).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma width_cost (hd : 2 ≤ d) (hh : 0 < h) (hu : h ≤ 1/(16*d)) (n : ℕ) :
    width h n * log (2*d/width h n)^3 ≤ h*log (2*d/h)^3 * (3/4:ℝ)^n := by
  induction n with
  | zero => simp [width]
  | succ n ih =>
    have hw := width_bounds hh n
    rw [show width h (n+1) = width h n/2 by simp [width,pow_succ]; ring]
    refine (mul_le_mul_of_nonneg_left (log_halving hd hu hw.1 hw.2) (half_pos hw.1).le).trans ?_
    rw [pow_succ (3/4:ℝ)]
    linarith only [ih]

/-- A single measurable majorant controls all the slopes at once. -/
def Controls (D : Cut Ω) (h A : ℝ) : Prop :=
  ∃ E : Ω → ℝ, Integrable E D.ν ∧
    (∀ᵐ y ∂D.ν, ∀ a : ℝ, 0 < a → a ≤ h → min 1 |D.slope a y - D.ω y| ≤ E y) ∧
    (∫ y, E y ∂D.ν) ≤ A

theorem Data.all_steps (H : Data D d) (hd : 2 ≤ d) (hM : 1 ≤ M)
    (hh : 0 < h) (hu : h ≤ 1/(16*d)) (hz : h*√M ≤ 1/4) :
    Controls D h (16*(6*10^12)*d*h*M*log (2*d/h)^3 +
        (4/M + (2/M)*(h*(10^10 * d * √M * log (2*d)^2)))) := by
  have hp : 0 < d := by linarith only [hd]
  have hm : 0 < M := zero_lt_one.trans_le hM
  have h₀ := hu.trans ((div_le_one (by positivity)).mpr (by linarith only [hd]))
  have ht : 0 < log (2*d/h) := by linarith only [log_lower hd hh h₀]
  have hi (n : ℕ) := H.short hM (width_bounds hh n).1
    ((mul_le_mul_of_nonneg_right (width_bounds hh n).2 (Real.sqrt_nonneg M)).trans hz)
  choose f hf hf' he hc using hi
  let A := 4*(6*10^12)*d*M * (h*log (2*d/h)^3)
  have hb (n : ℕ) : (∫ y, f n y ∂D.ν) ≤ A*(3/4:ℝ)^n := by
    refine (hc n).trans ?_
    have ht := mul_le_mul_of_nonneg_left (width_cost hd hh hu n)
      (by positivity : 0 ≤ 4*(6*10^12)*d*M)
    unfold A
    linarith only [ht]
  obtain ⟨E,hE,hE',hE₁,hE₂⟩ := majorize (by unfold A; positivity) hf hf' hb
  obtain ⟨Q,hQ,hQ',hQ₁,hQ₂⟩ := H.exceptional hM hh.le
  refine ⟨fun y => E y + Q y,hE.add hQ,?_,?_⟩
  · filter_upwards [hE₁,hQ₁,ae_all_iff.mpr he] with y hy hy' hy''
    intro a ha ha'
    by_cases hi : inside D M h y
    · obtain ⟨n,hn⟩ := envelope hh ha ha'
      have h₀ : inside D M (width h n) y :=
        fun t h' => hi t (Icc_subset_Icc le_rfl (width_bounds hh n).2 h')
      exact (min_le_right _ _).trans
        (((hy'' n h₀ a hn).trans (hy n)).trans (le_add_of_nonneg_right (hQ' _)))
    · exact (min_le_left _ _).trans ((hy' hi).trans (le_add_of_nonneg_left (hE' _)))
  · rw [integral_add hE hQ]
    exact add_le_add (hE₂.trans_eq (by unfold A; ring)) hQ₂

end Clock

end Kpz.Profile.UniformColour.Certificate
