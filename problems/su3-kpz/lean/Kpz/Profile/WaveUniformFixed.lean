module

public import Kpz.Profile.WaveUniformClock

/-!
# A finite step estimate for the profile

Expanding the squared chord as a cosine lets the first moment
of the truncated error control the difference of the two squared
norms. The estimate is uniform in the spatial coordinate.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

open MeasureTheory
open scoped ENNReal

namespace Clock

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d h M a E : ℝ}

lemma chord (u v : ℝ) : ‖phase u - phase v‖^2 = 2-2*cos (u-v) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,show ‖phase u‖ = 1 from Complex.norm_exp_I_mul_ofReal _,
    show ‖phase v‖ = 1 from Complex.norm_exp_I_mul_ofReal _,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,cos_sub]
  simp only [phase,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  ring

lemma chord_difference (x u v : ℝ) :
    |‖phase x - phase u‖^2 - ‖phase x - phase v‖^2| ≤ 4*min 1 |v-u| := by
  rw [chord,chord,show (2-2*cos (x-u)) - (2-2*cos (x-v)) =
    (-2)*(cos (x-u)-cos (x-v)) by ring,abs_mul,mul_min_of_nonneg _ _ (by norm_num)]
  have h := Real.abs_cos_sub_cos_le (x-u) (x-v)
  rw [show (x-u) - (x-v) = v-u by ring] at h
  have h' := (abs_sub _ _).trans (add_le_add (Real.abs_cos_le_one (x-u)) (Real.abs_cos_le_one (x-v)))
  rw [abs_of_neg (by norm_num : (-2:ℝ) < 0)]
  exact le_min (by linarith only [h']) (by linarith only [h,abs_nonneg (v-u)])

lemma second_norm {f : Ω → ℂ} {ν : Measure Ω} (hf : MemLp f 2 ν) :
    lpNorm f 2 ν ^ 2 = ∫ y, ‖f y‖^2 ∂ν := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [← one_div,← Real.sqrt_eq_rpow,Real.sq_sqrt (integral_nonneg (fun y => sq_nonneg _))]

theorem Controls.profile (H : Controls D h E) (hf : D.Finite) (hu : h ≤ 1)
    (ha : 0 < a) (ha' : a ≤ h) (x : ℝ) :
    |D.limitNorm x ^ 2 - D.norm a x ^ 2| ≤ 4*E := by
  obtain ⟨f,hi,he,hb⟩ := H
  have h₁ := hf.1 x
  have h₂ := hf.2 a ha (ha'.trans hu) x
  have hi₁ := (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mp h₁
  have hi₂ := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂
  rw [Cut.limitNorm,Cut.norm,second_norm h₁,second_norm h₂,← integral_sub hi₁ hi₂,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul 4) ?_).trans ?_
  · filter_upwards [he] with y hy
    rw [Real.norm_eq_abs]
    exact (chord_difference (x*D.p 0 y) (D.ω y) (D.slope a y)).trans
      (mul_le_mul_of_nonneg_left (hy _ ha ha') (by norm_num))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem Data.profile (H : Data D d) (hf : D.Finite) (hd : 2 ≤ d)
    (hh : 0 < h) (hu : h ≤ 1/(16*d)) (hm : 1 ≤ M) (hb : h*√M ≤ 1/4)
    (ha : 0 < a) (ha' : a ≤ h) (x : ℝ) :
    |D.limitNorm x ^ 2 - D.norm a x ^ 2| ≤ 4*costBound d h M := by
  have hp : 0 < d := by linarith only [hd]
  have ht : h ≤ 1 := hu.trans ((div_le_one (by positivity)).mpr (by linarith only [hd]))
  exact (H.cutoff hd hh hu hm hb).profile hf ht ha ha' x

variable {ε : ℝ}

/-- The logarithm is evaluated at the target tolerance. Thus the
step size can be chosen without solving an implicit equation. -/
def scale (d ε : ℝ) := log (10^21*d^2/ε^2)

def stepSize (d ε : ℝ) := 2*ε^2 / (10^18*d*(scale d ε)^3)

lemma scale_lower (hd : 2 ≤ d) (he : 0 < ε) (hu : ε ≤ 1) :
    1 ≤ log (2*d) ∧ log (2*d) ≤ scale d ε := by
  have hp : 0 < d := by linarith only [hd]
  refine ⟨by simpa using log_lower hd zero_lt_one le_rfl,?_⟩
  apply Real.log_le_log (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have hs := pow_le_one₀ he.le hu (n := 2)
  nlinarith only [mul_le_mul_of_nonneg_left hs hp.le,hd,sq_nonneg d,
    mul_le_mul_of_nonneg_left hd hp.le]

lemma stepSize_log (hd : 2 ≤ d) (he : 0 < ε) (hu : ε ≤ 1) :
    log (2*d/stepSize d ε) ≤ 6/5*scale d ε := by
  have hp : 0 < d := by linarith only [hd]
  have hb := scale_lower hd he hu
  have hs : 0 < scale d ε := zero_lt_one.trans_le (hb.1.trans hb.2)
  have hi : log (scale d ε/10) ≤ scale d ε/15 := by
    rw [show scale d ε/10 = scale d ε/15 * (3/2) by ring,
      Real.log_mul (by positivity) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (show 0 < scale d ε/15 by positivity),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)]
  have h₁ : 2*d/stepSize d ε = (10^21*d^2/ε^2)*(scale d ε/10)^3 := by
    unfold stepSize
    field_simp
  rw [h₁,Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
  change scale d ε + _ ≤ _
  linarith only [hi]

lemma stepSize_valid (hd : 2 ≤ d) (he : 0 < ε) (hu : ε ≤ 1) :
    0 < stepSize d ε ∧ stepSize d ε ≤ 1/(16*d) ∧
    1 ≤ 32/ε ∧ stepSize d ε * √(32/ε) ≤ 1/4 := by
  have hp : 0 < d := by linarith only [hd]
  have hb := scale_lower hd he hu
  have hs := hb.1.trans hb.2
  have ht := zero_lt_one.trans_le hs
  have hr := one_le_pow₀ hs (n := 3)
  have hm : 1 ≤ 32/ε := (one_le_div he).mpr (by linarith only [hu])
  have hs' : 0 < stepSize d ε := by unfold stepSize; positivity
  refine ⟨hs',?_,hm,?_⟩
  · unfold stepSize
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he' := pow_le_one₀ he.le hu (n := 2)
    nlinarith only [mul_le_mul_of_nonneg_left he' hp.le,mul_le_mul_of_nonneg_left hr hp.le,hd]
  have ht' : √(32/ε) ≤ 32/ε :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hm,by nlinarith only [hm]⟩
  refine (mul_le_mul_of_nonneg_left ht' hs'.le).trans ?_
  unfold stepSize
  field_simp
  nlinarith only [hu,hd,mul_le_mul_of_nonneg_left hr hp.le]

private lemma cost_le {T L J : ℝ} (hd : 2 ≤ d) (hh : 0 < h) (hu : h ≤ 1)
    (hm : 1 ≤ M) (ht : d*h ≤ T)
    (hl : log (2*d/h) ≤ L) (hj : log (2*d) ≤ J) :
    costBound d h M ≤ 10^15*T*M*L^3 + (4/M + 10^11*T*J^3) := by
  have hp : 0 < d := by linarith only [hd]
  have hm' := zero_lt_one.trans_le hm
  have hp' := (mul_pos hp hh).trans_le ht
  have hl' := zero_le_one.trans (log_lower hd hh hu)
  have hj' : 0 ≤ log (2*d) := Real.log_nonneg (by linarith only [hd])
  unfold costBound
  refine add_le_add ?_ (add_le_add le_rfl ?_)
  · gcongr
  · refine le_trans (div_le_self (by positivity) (Real.one_le_sqrt.mpr hm)) ?_
    gcongr

theorem stepSize_error (hd : 2 ≤ d) (he : 0 < ε) (hu : ε ≤ 1) :
    4*costBound d (stepSize d ε) (32/ε) < ε := by
  have hp : 0 < d := by linarith only [hd]
  have hb := scale_lower hd he hu
  have hs := hb.1.trans hb.2
  have ht := zero_lt_one.trans_le hs
  obtain ⟨ha,ha',hm,_⟩ := stepSize_valid hd he hu
  have hh' : stepSize d ε ≤ 1 := ha'.trans ((div_le_one (by positivity)).mpr
    (by linarith only [hd]))
  have hc := cost_le hd ha hh' hm le_rfl (stepSize_log hd he hu) hb.2
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)) ?_
  have h₁ : 10^15*(d*stepSize d ε)*(32/ε)*(6/5*scale d ε)^3 =
      (64/1000)*(6/5)^3*ε := by
    unfold stepSize
    field_simp
    norm_num
  have h₂ : 10^11*(d*stepSize d ε)*scale d ε^3 = 2/10^7*ε^2 := by
    unfold stepSize
    field_simp
  rw [h₁,h₂,div_div_eq_mul_div]
  nlinarith only [he,mul_le_of_le_one_right he.le hu]

theorem Data.tolerance (H : Data D d) (hf : D.Finite) (hd : 2 ≤ d)
    (he : 0 < ε) (hu : ε ≤ 1) (ha : 0 < a) (ha' : a ≤ stepSize d ε) (x : ℝ) :
    |D.limitNorm x ^ 2 - D.norm a x ^ 2| < ε := by
  obtain ⟨hh,ht,hm,hz⟩ := stepSize_valid hd he hu
  exact (H.profile hf hd hh ht hm hz ha ha' x).trans_lt (stepSize_error hd he hu)

private lemma log_ten : log 10 ≤ 7/3 := by
  have h : (10:ℝ)^3 ≤ exp 7 := by
    rw [show (7:ℝ) = (↑(7:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    have hp : 27/10 ≤ exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp 7)
  have h' := (Real.log_le_iff_le_exp (by positivity)).mpr h
  rw [Real.log_pow,Nat.cast_ofNat] at h'
  linarith only [h']

lemma four_valid (hd : 2 ≤ d) :
    0 < 5/(10^36*d) ∧ 5/(10^36*d) ≤ 1/(16*d) ∧
    5/(10^36*d) * √36000000 ≤ 1/4 := by
  have hp : 0 < d := by linarith only [hd]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hd]
  · rw [show (36000000:ℝ) = (6000:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num),
      div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hd]

theorem four_error (hd : 2 ≤ d) (hu : d ≤ 4) :
    4*costBound d (5/(10^36*d)) 36000000 < 1/10^6 := by
  have hp : 0 < d := by linarith only [hd]
  obtain ⟨hh,ht,_⟩ := four_valid hd
  have hs : 5/(10^36*d) ≤ 1 := ht.trans (div_le_one (by positivity) |>.mpr
    (by linarith only [hd]))
  have h₁ : log (2*d) ≤ 3 := by
    refine (Real.log_le_log (by positivity) (show 2*d ≤ 10 by linarith only [hu])).trans ?_
    linarith only [log_ten]
  have h₂ : log (2*d/(5/(10^36*d))) ≤ 87 := by
    have h' : 2*d/(5/(10^36*d)) ≤ 10^37 := by
      rw [div_div_eq_mul_div,div_le_iff₀ (by norm_num)]
      nlinarith only [mul_self_le_mul_self hp.le hu]
    have hb := Real.log_le_log (by positivity) h'
    rw [Real.log_pow,Nat.cast_ofNat] at hb
    linarith only [hb,log_ten]
  have ht' : d*(5/(10^36*d)) ≤ 5/10^36 := by
    field_simp
    exact le_rfl
  have hc := cost_le hd hh hs (by norm_num : (1:ℝ) ≤ 36000000) ht' h₂ h₁
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)) (by norm_num)

/-- A single normalized step cutoff applies at two, three and four colours. -/
theorem Data.four (H : Data D d) (hf : D.Finite) (hd : 2 ≤ d) (hu : d ≤ 4)
    (ha : 0 < a) (ha' : a ≤ 5/(10^36*d)) (x : ℝ) :
    |D.limitNorm x ^ 2 - D.norm a x ^ 2| < 1/10^6 := by
  obtain ⟨hh,ht,hz⟩ := four_valid hd
  exact (H.profile hf hd hh ht (by norm_num) hz ha ha' x).trans_lt (four_error hd hu)

end Clock

end Kpz.Profile.UniformColour.Certificate
