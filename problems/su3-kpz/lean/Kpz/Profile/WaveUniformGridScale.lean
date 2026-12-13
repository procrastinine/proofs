import Kpz.Profile.WaveUniformIntermediate

/-!
# Dimensions of the finite comparison grid

There are two displacements to compare on the same disk. We divide
their common long time into pieces of equal duration and leave the
two shorter times intact. Keeping both the upper and lower bounds on
the duration lets us apply the fixed-step estimate to every cell.
-/

noncomputable section

open Real Set

namespace Kpz.Profile.UniformColour.Certificate.Segment

variable {d x : ℝ}

def finishTime (d x : ℝ) := 1/middleStep d - x/2

def cellShape (d : ℝ) := d^(-(1207/2000:ℝ))

def padding (d : ℝ) := (1/7)*log (2*d)*d^(-(1207/4000:ℝ))

structure Sampling (d x : ℝ) where
  r : ℕ
  s : ℝ
  positive : 0 < r
  low : sharedCutoff d (1243/1000) ≤ s
  high : s ≤ 2*sharedCutoff d (1243/1000)
  balance : 1/fineStep d - finishTime d x = r*s

lemma finish_bounds (hd : Large d) (hx : x ∈ Icc (0:ℝ) 5) :
    finishTime d x ∈ Icc 0 (d^(1/2:ℝ)) := by
  rw [finishTime,middleStep,Real.rpow_neg hd.positive.le,one_div ((d^(1/2:ℝ))⁻¹),inv_inv]
  exact ⟨by linarith only [hx.2,hd.power 1 (a := 1/2) (by norm_num) (by norm_num)],
    by linarith only [hx.1]⟩

lemma Sampling.exists_of_large (hd : Large d) (hx : x ∈ Icc (0:ℝ) 5) :
    Nonempty (Sampling d x) := by
  have hp := hd.positive
  have hc : 0 < sharedCutoff d (1243/1000) := by unfold sharedCutoff; positivity
  have hc' : sharedCutoff d (1243/1000) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hd.one (by norm_num)
  have ht : sharedCutoff d (1243/1000) ≤ 1/fineStep d - finishTime d x := by
    rw [fineStep,Real.rpow_neg hp.le,one_div,inv_inv]
    have ha : d^(1/2:ℝ) ≤ d := by
      exact (Real.rpow_le_rpow_of_exponent_le hd.one (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    have hb := mul_le_mul_of_nonneg_left (hd.power 1 (a := 243/1000) (by norm_num) (by norm_num)) hp.le
    rw [mul_comm d (d^(243/1000:ℝ)),← Real.rpow_add_one hp.ne', show (243:ℝ)/1000+1=1243/1000 by norm_num] at hb
    linarith only [hd.one,hc',ha,hb,(finish_bounds hd hx).2]
  obtain ⟨r,s,hr,h₁,h₂,h₃⟩ := near hc ht
  exact ⟨r,s,hr,h₁,h₂,h₃⟩

lemma shared_geometry (hd : Large d) :
    0 < sharedRadius d ∧ fineStep d ≤ middleStep d ∧
      6*sharedRadius d*(2*middleStep d) ≤ 1 := by
  have hp := hd.positive
  refine ⟨by unfold sharedRadius; positivity,
    Real.rpow_le_rpow_of_exponent_le hd.one (by norm_num),?_⟩
  have hh : sharedRadius d * middleStep d ≤ 1/12 := by
    rw [sharedRadius,middleStep,← Real.rpow_add hp,show (9:ℝ)/250+-(1/2) = -(58/125) by norm_num,
      Real.rpow_neg hp.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hd.power 2 (a := 58/125) (by norm_num) (by norm_num)])
  linarith only [hh]

lemma padding_bounds (hd : Large d) :
    0 ≤ padding d ∧ 6000*cellShape d*(log (2*d)/575)^2 ≤ padding d ^ 2 := by
  have hp := hd.positive
  have hl := Real.log_nonneg (show 1 ≤ 2*d by linarith only [hd.one])
  refine ⟨by unfold padding; positivity,?_⟩
  rw [padding,mul_pow,← Real.rpow_mul_natCast hp.le,cellShape,
    show -(1207/4000:ℝ)*(↑(2:ℕ):ℝ) = -(1207/2000) by norm_num]
  linarith only [show 0 ≤ d^(-(1207/2000:ℝ))*log (2*d)^2 by positivity]

namespace Sampling

variable (S : Sampling d x)

def k := S.r + ⌊S.r * padding d⌋₊ + 1

def w := (fineStep d ^ 2 / S.s) ^ (1/3 : ℝ)

lemma time (hd : Large d) : 0 < S.s :=
  lt_of_lt_of_le (by have := hd.positive; unfold sharedCutoff; positivity) S.low

lemma interval (hd : Large d) :
    fineStep d ^ 2 ≤ S.s ∧ sharedRadius d ^ 2 * S.s ≤ 2*cellShape d := by
  have hp := hd.positive
  refine ⟨le_trans ?_ S.low,(mul_le_mul_of_nonneg_left S.high (sq_nonneg _)).trans_eq ?_⟩
  · rw [fineStep,← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hd.one (by norm_num)
  rw [mul_left_comm,sharedRadius,sharedCutoff,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp,cellShape]
  norm_num

lemma cube (hd : Large d) : S.s*S.w^3 = fineStep d^2 := by
  have hs := S.time hd
  rw [w,← Real.rpow_mul_natCast (by positivity),show (1/3:ℝ)*(↑(3:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one,mul_div_cancel₀ _ hs.ne']

lemma bounds (hd : Large d) : 0 < S.w ∧ S.w ≤ cellShape d ∧
    S.w ≤ 1/10^9 ∧ 10^10 ≤ d*S.w := by
  have hp := hd.positive
  have hw : 0 < S.w := by have := S.time hd; have := hd.fine.1; unfold w; positivity
  have hb : 0 < cellShape d := by unfold cellShape; positivity
  have he : sharedCutoff d (1243/1000) * cellShape d ^ 3 = fineStep d ^ 2 := by
    rw [sharedCutoff,cellShape,fineStep,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,
      ← Real.rpow_mul_natCast hp.le]
    norm_num
  have hu : S.w ≤ cellShape d := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hb.le
    apply le_of_mul_le_mul_left _ (S.time hd)
    rw [S.cube hd,← he]
    exact mul_le_mul_of_nonneg_right S.low (by positivity)
  have hl : cellShape d/2 ≤ S.w := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hw.le
    apply le_of_mul_le_mul_left _ (S.time hd)
    rw [S.cube hd,← he]
    linarith only [mul_le_mul_of_nonneg_right S.high (show 0 ≤ cellShape d^3 by positivity),
      he, sq_nonneg (fineStep d)]
  refine ⟨hw,hu,hu.trans ?_,le_trans ?_ (mul_le_mul_of_nonneg_left hl hp.le)⟩
  · rw [cellShape,Real.rpow_neg hp.le,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (hd.power 9 (a := 1207/2000) (by norm_num) (by norm_num))
  rw [← mul_div_assoc,cellShape,mul_comm d (d^(-(1207/2000:ℝ))),← Real.rpow_add_one hp.ne']
  linarith only [hd.power 11 (a := -(1207/2000)+1) (by norm_num) (by norm_num)]

end Sampling

lemma shared_log (hd : Large d) : 1 ≤ log (2*d) := by
  linarith only [hd.log_bound,Real.log_le_log hd.positive (show d ≤ 2*d by
    linarith only [hd.positive])]

lemma scaled_log (hd : Large d) : 1 ≤ log (2*d)/575 := by
  linarith only [hd.log_bound,Real.log_le_log hd.positive (show d ≤ 2*d by
    linarith only [hd.positive])]

lemma sharedCost_square (hd : Large d) :
    sharedCost d ^ 2 = (6.1^2)*log (2*d)*d^(-(47/800:ℝ)) := by
  have hl := zero_lt_one.trans_le (shared_log hd)
  rw [sharedCost,mul_pow,mul_pow,Real.sq_sqrt hl.le,← Real.rpow_mul_natCast hd.positive.le]
  norm_num

lemma sharedCost_nonneg (hd : Large d) : 0 ≤ sharedCost d := by
  have hp := hd.positive
  unfold sharedCost
  positivity

lemma Sampling.long_cost (S : Sampling d x) (hd : Large d) (hx : x ∈ Icc (0:ℝ) 5) :
    let R := sharedRadius d
    16*R^2/d*S.s*S.r*(16*padding d) ≤ (R*sharedCost d)^2 := by
  intro R
  have hp := hd.positive
  have hl := zero_lt_one.trans_le (shared_log hd)
  have hs : S.s*S.r ≤ d^(1243/1000:ℝ) := by
    rw [mul_comm,← S.balance,fineStep,Real.rpow_neg hp.le,one_div,inv_inv]
    exact sub_le_self _ (finish_bounds hd hx).1
  have hi : d^(1243/1000:ℝ)*d^(-(1207/4000:ℝ))/d = d^(-(47/800:ℝ)) := by
    rw [← Real.rpow_add hp,← Real.rpow_sub_one hp.ne']
    norm_num
  have hv := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 16*R^2/d*(16*padding d) from mul_nonneg (by positivity)
      (mul_nonneg (by norm_num) (padding_bounds hd).1))
  have hu := mul_le_mul_of_nonneg_left
    (show (256:ℝ)/7 ≤ 6.1^2 by norm_num)
    (show 0 ≤ R^2*log (2*d)*(d^(1243/1000:ℝ)*d^(-(1207/4000:ℝ))/d) by positivity)
  rw [mul_pow,sharedCost_square hd,← hi]
  unfold padding at hv ⊢
  simp only [div_eq_mul_inv] at hv hu ⊢
  linarith only [hv,hu]

lemma short_cost (hd : Large d) (hx : x ∈ Icc (0:ℝ) 5) :
    let R := sharedRadius d
    16*R^2/d*finishTime d x ≤ (R*sharedCost d / 100)^2 := by
  intro R
  have hp := hd.positive
  have hs : 10^6 * (finishTime d x / d) ≤ d^(-(47/800:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (finish_bounds hd hx).2 hp.le)
      (by norm_num : (0:ℝ) ≤ 10^6)).trans ?_
    rw [← Real.rpow_sub_one hp.ne']
    refine (mul_le_mul_of_nonneg_right (hd.power 6 (a := 353/800) (by norm_num) (by norm_num))
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp]
    norm_num
  have hh := mul_le_mul (show (16:ℝ)/100 ≤ 6.1^2*log (2*d) by
    linarith only [shared_log hd]) hs
    (mul_nonneg (by norm_num) (div_nonneg (finish_bounds hd hx).1 hp.le))
    (by linarith only [shared_log hd])
  rw [div_pow,mul_pow,sharedCost_square hd]
  have ht := mul_le_mul_of_nonneg_left hh (sq_nonneg R)
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

end Kpz.Profile.UniformColour.Certificate.Segment
