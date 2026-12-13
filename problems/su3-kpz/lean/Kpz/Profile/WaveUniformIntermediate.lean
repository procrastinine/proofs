module

public import Kpz.Profile.WaveUniformMix
public import Kpz.Profile.WaveUniformPrices
public import Kpz.Profile.WaveUniformSegments

/-!
# Comparing a derivative with the first centred measurement

A single disk radius works on the whole path. The three variance
terms come from the long diagonal and its two final edges. The
mean is controlled by comparing two first divided differences.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d t x : ℝ}

def fineStep (d : ℝ) := d^(-(1243/1000:ℝ))
def fineBand (d : ℝ) := 4*d^(1/40:ℝ)

lemma Large.fine (hd : Large d) :
    0 < fineStep d ∧ fineStep d ≤ 1/(16*d) ∧ 1 ≤ fineBand d ∧
    fineStep d * √(fineBand d) ≤ 1/4 ∧ fineStep d ≤ 1 := by
  have h₀ := hd.positive
  have hs : 0 < fineStep d := by unfold fineStep; positivity
  have h₁ : d*fineStep d = d^(-(243/1000:ℝ)) := by
    rw [fineStep,mul_comm,← Real.rpow_add_one h₀.ne']
    norm_num
  have h₂ : d*fineStep d*fineBand d = 4*d^(-(109/500:ℝ)) := by
    rw [h₁,fineBand,mul_left_comm,← Real.rpow_add h₀]; norm_num
  have h₃ : 1 ≤ fineBand d := by
    unfold fineBand
    linarith only [Real.one_le_rpow hd.one (by norm_num : (0:ℝ) ≤ 1/40)]
  have h₄ : d*fineStep d*fineBand d ≤ 1/16 := by
    rw [h₂,Real.rpow_neg h₀.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [hd.power 2 (a := 109/500) (by norm_num) (by norm_num)]
  have h₅ : d*fineStep d ≤ 1/16 :=
    (le_mul_of_one_le_right (by positivity) h₃).trans h₄
  refine ⟨hs,?_,h₃,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [h₅]
  · have hm : √(fineBand d) ≤ fineBand d := Real.sqrt_le_iff.mpr
      ⟨zero_le_one.trans h₃, by nlinarith only [h₃]⟩
    refine (mul_le_mul_of_nonneg_left hm hs.le).trans ?_
    have hj := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hs.le hd.one)
      (zero_le_one.trans h₃)
    linarith only [hj,h₄]
  exact (le_mul_of_one_le_left hs.le hd.one).trans (h₅.trans (by norm_num))

private theorem clock_estimate (hd : Large d) :
    4*Clock.costBound d (fineStep d) (fineBand d) ≤ Price.clock d := by
  obtain ⟨hh,_,hm,_,hu⟩ := hd.fine
  have h₀ := hd.positive
  have h₁ : log (2*d) ≤ log (2*d/fineStep d) := Real.log_le_log (by positivity)
    ((le_div_iff₀ hh).mpr (mul_le_of_le_one_right (by positivity) hu))
  have h₂ : 0 ≤ log (2*d) := Real.log_nonneg (by linarith only [hd.ten])
  have h₃ : log (2*d/fineStep d) ≤ 0.0000063 * d^(1/30:ℝ) := by
    refine le_trans ?_ (hd.linear 8 (a := 2243/1000) (b := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [expMinorant]))
    rw [Real.log_div (by positivity) hh.ne', Real.log_mul (by norm_num) h₀.ne',
      fineStep,Real.log_rpow h₀]
    linarith only [Real.log_two_lt_d9]
  have h₄ : log (2*d/fineStep d)^3 ≤ 3/10^16 * d^(1/10:ℝ) := by
    refine (pow_le_pow_left₀ (h₂.trans h₁) h₃ 3).trans ?_
    rw [mul_pow,← Real.rpow_mul_natCast h₀.le,show (1/30:ℝ)*(3:ℕ) = 1/10 by norm_num]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hm' := zero_le_one.trans hm
  have h₅ : (10:ℝ)^11*(d*fineStep d)*log (2*d)^3 / √(fineBand d) ≤
      10^11*(d*fineStep d)*fineBand d*log (2*d/fineStep d)^3 := by
    refine (div_le_self (by positivity) (Real.one_le_sqrt.mpr hm)).trans ?_
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) hm)
      (pow_le_pow_left₀ h₂ h₁ 3) (by positivity) (by positivity)
  have h₆ : d*fineStep d*fineBand d * log (2*d/fineStep d)^3 ≤
      2/10^16 * d^(-(1/40:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ d*fineStep d*fineBand d)).trans ?_
    rw [fineStep, fineBand, mul_comm d, ← Real.rpow_add_one h₀.ne',
      mul_left_comm (d^_), ← Real.rpow_add h₀,mul_mul_mul_comm,← Real.rpow_add h₀]
    have hh : d^(-(59/500:ℝ)) ≤ d^(-(1/40:ℝ))/10 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<10)]
      have ht := hd.power 1 (a := 93/1000) (by norm_num) (by norm_num)
      rw [pow_one] at ht
      refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ d^(-(59/500:ℝ)))).trans_eq ?_
      rw [← Real.rpow_add h₀]
      norm_num
    norm_num
    linarith only [hh,show 0 ≤ d^(-(1/40:ℝ)) by positivity]

  have h₇ : 4/fineBand d = d^(-(1/40:ℝ)) := by
    rw [fineBand,Real.rpow_neg h₀.le]
    field_simp
  unfold Clock.costBound Price.clock
  linarith only [h₅,h₆,h₇,show 0 ≤ d^(-(1/40:ℝ)) by positivity]

theorem Clock.Data.first_step (h : Clock.Data D d) (hd : Large d) (hf : D.Finite) (x : ℝ) :
    |D.limitNorm x ^ 2 - D.norm (fineStep d) x ^ 2| ≤ Price.clock d := by
  obtain ⟨hp,hu,hm,hz,_⟩ := hd.fine
  exact (h.profile hf (by linarith only [hd.ten]) hp hu hm hz hp le_rfl x).trans (clock_estimate hd)

def basePhase (D : Cut Ω) (d x : ℝ) (y : Ω) :=
  phase (D.slope (fineStep d) y - x * D.p 0 y)

theorem base_cost (hm : ∀ t, Measurable (D.p t)) (hf : D.Finite) (hd : Large d) (x : ℝ) :
    MemLp (1-basePhase D d x) 2 D.ν ∧
    lpNorm (1-basePhase D d x) 2 D.ν = D.norm (fineStep d) x := by
  obtain ⟨hh,_,_,_,hu⟩ := hd.fine
  have hi := hf.2 _ hh hu x
  have hB : Measurable (basePhase D d x) := by
    unfold basePhase Cut.slope phase
    fun_prop
  have hM : AEStronglyMeasurable (1-basePhase D d x) D.ν :=
    (measurable_const.sub hB).aestronglyMeasurable
  have he : ∀ᵐ y ∂D.ν, ‖(D.space x-D.shifted (fineStep d)) y‖ =
      ‖(1-basePhase D d x) y‖ := ae_of_all _ fun y => phase_sub _ _
  have he' := eLpNorm_congr_norm_ae hi.aestronglyMeasurable hM he (p := 2)
  refine ⟨hi.norm.mono' hM (he.mono (fun _ hy => hy.ge)),?_⟩
  rw [Cut.norm,← toReal_eLpNorm,← toReal_eLpNorm,he']

namespace Segment

def sharedRadius (d : ℝ) := d^(9/250:ℝ)
def sharedCutoff (d p : ℝ) := d^(-(p/2+27/500:ℝ))
def sharedCost (d : ℝ) := 6.1*√(log (2*d))*d^(-(47/1600:ℝ))

/-- A reference cut bounds all the small increments used in the grid. -/
def CellControl (D : Cut Ω) (n : ℝ) : Prop :=
  ∀ b, lpNorm (1 - Clock.centre D b (1/10^9) 0) 2 D.ν ≤ 0.2*log (2*n)

/-- A finite path comparison controls the two ends and the diagonal
simultaneously. The deterministic drift is stated separately so the
comparison can be applied along a whole circle. -/
def IntermediateLaw (D : Cut Ω) (d : ℝ) : Prop :=
  CellControl D d → ∀ x ∈ Icc (0:ℝ) 5, let R := sharedRadius d
    let v := middleStep d
    ∀ A : ℝ, (∀ z : ℝ, |z| ≤ R → |secant R z (fineStep d) - secant R z v +
        x/2 * (kernel R z v - kernel R z 0)| ≤ A) →
      lpNorm (basePhase D d x - Clock.centre D (v/2) v x) 2 D.ν ≤
        4/R * (1.1*log (2*d) + R^2*A + 1.02*R*sharedCost d)

private lemma shared_drift (hd : Large d) (hx : x ∈ Icc (0:ℝ) 5)
    {z : ℝ} (hz : |z| ≤ sharedRadius d) :
    let R := sharedRadius d
    let v := middleStep d
    |secant R z (fineStep d) - secant R z v + x/2 * (kernel R z v - kernel R z 0)| ≤
      2000*v*R^2 := by
  intro R v
  have h₀ := hd.positive
  have h₁ : 1 ≤ R := Real.one_le_rpow hd.one (by norm_num)
  have hr := zero_lt_one.trans_le h₁
  have hv : 0 < v := by unfold v middleStep; positivity
  have hh := hd.fine.1
  have hl : fineStep d ≤ v := Real.rpow_le_rpow_of_exponent_le hd.one (by norm_num)
  have hu : R*v ≤ 1/2 := by
    unfold R v sharedRadius middleStep
    rw [← Real.rpow_add h₀,show (9/250:ℝ)+-(1/2) = -(58/125) by norm_num,
      Real.rpow_neg h₀.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hd.power 1 (a := 58/125) (by norm_num) (by norm_num)])
  have h₃ := deviation hr hz hh ((mul_le_mul_of_nonneg_left hl hr.le).trans hu)
  have h₄ := deviation hr hz hv hu
  have h₅ : |secant R z v| ≤ 304*R := by
    have hz' : |4*z| ≤ 4*R := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
      exact mul_le_mul_of_nonneg_left hz (by norm_num)
    linarith only [abs_sub_abs_le_abs_sub (secant R z v) (4*z),hz',h₄,
      mul_le_mul_of_nonneg_left hu hr.le]
  have h₆ : |x/2 * (kernel R z v - kernel R z 0)| ≤ 5/2*(304*R*v) := by
    rw [abs_mul,abs_of_nonneg (by linarith only [hx.1] : 0 ≤ x/2)]
    have he : |kernel R z v - kernel R z 0| ≤ 304*R*v := by
      rw [secant,abs_div, abs_of_pos hv,div_le_iff₀ hv] at h₅
      exact h₅
    exact mul_le_mul (by linarith only [hx.2]) he (abs_nonneg _) (by norm_num)
  have h₇ := abs_sub_le (secant R z (fineStep d)) (4*z) (secant R z v)
  rw [abs_sub_comm (4*z)] at h₇
  refine (abs_add_le _ _).trans ?_
  linarith only [h₇,h₆,h₄,h₃,mul_le_mul_of_nonneg_left hl (sq_nonneg R),
    mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ R*v),show 0 ≤ R*v by positivity]

private lemma combined_cost (hd : Large d) :
    let R := sharedRadius d
    4/R * (1.1*log (2*d) + R^2*(2000*middleStep d*R^2) +
      1.02*R*sharedCost d) ≤ Price.intermediate d := by
  intro R
  have h₀ := hd.positive
  have hr : 0 < R := by unfold R sharedRadius; positivity
  have hl : log (2*d) ≤ log d + 1 := by
    rw [Real.log_mul (by norm_num) h₀.ne']
    linarith only [Real.log_two_lt_d9]
  have h₁ : log (2*d)*d^(-(9/250:ℝ)) ≤ 6*d^(-(7/250:ℝ)) := by
    have h := Price.linear_price hd 2 (a := 1) (b := 1) (C := 6)
      (p := 9/250) (q := 7/250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [expMinorant])
    rw [one_mul] at h
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans h
  have h₂ : d^(-(49/125:ℝ)) ≤ 0.000001*d^(-(7/250:ℝ)) := by
    simpa only [one_mul] using Price.constant_price hd 6 (p := 49/125) (b := 1)
      (q := 7/250) (C := 0.000001) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [expMinorant])
  have h₃ : √(log (2*d))*d^(-(47/1600:ℝ)) ≤ 12*d^(-(7/250:ℝ)) := by
    have hs : log (2*d) ≤ 12^2*d^((47/1600-7/250)*(2:ℕ):ℝ) := by
      rw [← one_mul (log d)] at hl
      exact hl.trans (hd.linear 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [expMinorant]))
    have hs' : √(log (2*d)) ≤ 12*d^(47/1600-7/250:ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,← Real.rpow_mul_natCast h₀.le]; exact hs⟩
    refine (mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ d^(-(47/1600:ℝ)))).trans_eq ?_
    rw [mul_assoc,← Real.rpow_add h₀]; norm_num
  have hr' : R⁻¹ = d^(-(9/250:ℝ)) := (Real.rpow_neg h₀.le _).symm
  have ht : middleStep d * R^3 = d^(-(49/125:ℝ)) := by
    unfold middleStep R sharedRadius
    rw [← Real.rpow_mul_natCast h₀.le,← Real.rpow_add h₀]; norm_num
  rw [show 4/R * (1.1*log (2*d) + R^2*(2000*middleStep d*R^2) + 1.02*R*sharedCost d) =
      4.4*log (2*d)*R⁻¹ + 8000*(middleStep d*R^3)+4.08*sharedCost d by field_simp; ring,
    hr',ht,Price.intermediate,sharedCost]
  linarith only [h₁,h₂,h₃,show 0 ≤ d^(-(7/250:ℝ)) by positivity]

theorem IntermediateLaw.estimate (h : IntermediateLaw D d) (hcell : CellControl D d) (hd : Large d)
    (hx : x ∈ Icc (0:ℝ) 5) :
    lpNorm (basePhase D d x - Clock.centre D (middleStep d/2) (middleStep d) x) 2 D.ν ≤
      Price.intermediate d := by
  exact (h hcell x hx _ (fun _ hz => shared_drift hd hx hz)).trans (combined_cost hd)

end Segment

end Kpz.Profile.UniformColour.Certificate
