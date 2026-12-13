module

public import Kpz.Profile.WaveUniformIntermediate

/-!
# Cost of summing the finite time comparisons
-/

@[expose] public section

noncomputable section

open Real

namespace Kpz.Profile.UniformColour.Certificate.Clock

variable {d : ℝ}

def testBand (d : ℝ) := 100*d^(1/40:ℝ)
def testCost (d : ℝ) := 10^28 * log d ^ 4

lemma test_range (hd : Large d) : 1 ≤ testBand d ∧ testBand d ≤ 1/fineStep d ∧
    1 ≤ testCost d := by
  have h := hd.positive
  refine ⟨?_,?_,?_⟩
  · unfold testBand
    linarith only [Real.one_le_rpow hd.one (by norm_num : (0:ℝ) ≤ 1/40)]
  · rw [testBand,fineStep,Real.rpow_neg h.le,one_div ((d^(1243/1000:ℝ))⁻¹),inv_inv]
    have h₁ := hd.power 2 (a := 609/500) (by norm_num) (by norm_num)
    refine (mul_le_mul_of_nonneg_right (by norm_num at h₁; exact h₁ : 100 ≤ d^(609/500:ℝ))
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_add h]
    norm_num
  unfold testCost
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith only [hd.log_bound]))

private lemma comparison_sum (hd : Large d) :
    72*(1000*testCost d)+4*(10^4*testCost d*log (1/fineStep d))+304*10^10 ≤
      6*10^32*(log d)^5 := by
  have hp := hd.positive
  have hl := hd.log_bound
  have hh := one_le_pow₀ (by linarith only [hl] : 1 ≤ log d) (n := 4)
  rw [testCost,fineStep,Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_rpow hp]
  linarith only [hh,mul_le_mul_of_nonneg_right hl (pow_nonneg (by linarith only [hl] : 0 ≤ log d) 4)]

private lemma log_fifth (hd : Large d) :
    6*10^34*(log d)^5 ≤ 4*d^(193/1000:ℝ) := by
  have h := hd.linear 9 (a := 1) (b := 0) (C := 0.00000014) (p := 193/5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expMinorant])
  rw [one_mul,add_zero] at h
  have hu := pow_le_pow_left₀ (Real.log_nonneg hd.one) h 5
  rw [mul_pow,← Real.rpow_mul_natCast hd.positive.le,show (193/5000:ℝ)*(5:ℕ)=193/1000 by norm_num] at hu
  have hp := hd.positive
  linarith only [hu,show 0 ≤ d^(193/1000:ℝ) by positivity]

theorem test_price (hd : Large d) :
    let M := testBand d
    let c := testCost d
    let h := fineStep d
    304/M+M*(72*(1000*c)+4*(10^4*c*log (1/h))+304*10^10)*d*h ≤ Price.clock d := by
  intro M c h
  have hp := hd.positive
  have ht : 0 < h := hd.fine.1
  have hm : 0 < M := zero_lt_one.trans_le (test_range hd).1
  have he : 304/M = 3.04*d^(-(1/40:ℝ)) := by
    rw [Real.rpow_neg hp.le]
    unfold M testBand
    field_simp
    ring
  have hv : M*(6*10^32*(log d)^5)*d*h ≤ 4*d^(-(1/40:ℝ)) := by
    rw [show M*(6*10^32*(log d)^5)*d*h = 6*10^34*(log d)^5 *
      (d^(1/40:ℝ)*d*fineStep d) by unfold M testBand h; ring]
    refine (mul_le_mul_of_nonneg_right (log_fifth hd) (by
      have := hd.fine.1
      positivity)).trans_eq ?_
    rw [fineStep,← Real.rpow_add_one hp.ne',← Real.rpow_add hp,mul_assoc,← Real.rpow_add hp]
    norm_num
  rw [he,Price.clock]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (comparison_sum hd) hm.le) hp.le) ht.le
  change 3.04*d^(-(1/40:ℝ)) + M*(72*(1000*testCost d) +
    4*(10^4*testCost d*log (1/fineStep d))+304*10^10)*d*h ≤ _
  linarith only [hs,hv,show 0 ≤ d^(-(1/40:ℝ)) by positivity]

end Kpz.Profile.UniformColour.Certificate.Clock
