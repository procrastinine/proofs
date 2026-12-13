import Kpz.Profile.WaveFirstKernel

/-!
# Absorbing the strip and smearing errors at finite resolution
-/

noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet


namespace Strip
variable {N D C s d : ℝ}

private lemma smearing_height_nat (n : ℕ) (hn : n ≠ 0) (hN : 10^8 ≤ N) :
    10/11 ≤ 1-(N⁻¹)^n ∧ 1-(N⁻¹)^n < 1 := by
  have h : 0 < N := by linarith
  have hh : N⁻¹ ≤ 1/11 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  constructor
  swap
  · linarith only [pow_pos (inv_pos.mpr h) n]
  linarith only [hh,pow_le_of_le_one (by positivity : 0 ≤ N⁻¹)
    (by linarith only [hh]) hn]

lemma smearing_height (hN : 10^8 ≤ N) :
    10/11 ≤ 1-(N⁻¹)^400 ∧ 1-(N⁻¹)^400 < 1 :=
  smearing_height_nat 400 (by decide) hN

lemma boundary_price (hd : 2 ≤ d) (hN : 10^8 ≤ N) (hD : 1/(4*N^3) ≤ D)
    (hs : 1 ≤ s) (hC : 10^15 ≤ C) (x : ℝ) :
    C*d*D^2*(s+|x|)^2*14 + 10^12*(1+x^2)*((N⁻¹)^12+D^2) +
      (2+d)*(1400*(1-(1-(N⁻¹)^400))) ≤
      15*C*d*D^2*(s+|x|)^2 := by
  have h : 0 < N := by linarith
  have h' : 1 ≤ N := by linarith
  have hi : N⁻¹ ≤ 1 := (inv_le_one₀ h).mpr h'
  have ht : (N⁻¹)^12 ≤ D^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hD 2)
    rw [inv_pow,div_pow,one_pow,← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [mul_pow,← pow_mul,show (12:ℕ)=6+3*2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (4:ℝ)^2 ≤ 10^8).trans
      (hN.trans (le_self_pow₀ h' (by decide : 6 ≠ 0)))) (by positivity)
  have h₁ : (N⁻¹)^400 ≤ D^2 := (pow_le_pow_of_le_one (by positivity) hi
    (by decide : (12:ℕ) ≤ 400)).trans ht
  have h₂ : 1+x^2 ≤ (s+|x|)^2 := by
    rw [add_sq,sq_abs]
    linarith only [one_le_pow₀ hs (n:=2),show 0 ≤ 2*s*|x| by positivity]
  have h₃ : 1 ≤ (s+|x|)^2 := by linarith only [h₂,sq_nonneg x]
  have ha : 10^12*(1+x^2)*((N⁻¹)^12+D^2) ≤
      (10:ℝ)^12*(s+|x|)^2*(D^2+D^2) := by gcongr
  have hb : (2+d)*(1400*(1-(1-(N⁻¹)^400))) ≤ (2*d)*(1400*D^2) := by
    rw [sub_sub_cancel]
    have hc : 2+d ≤ 2*d := by linarith
    gcongr
  have hc := mul_le_mul_of_nonneg_right hC (show 0 ≤ d*D^2*(s+|x|)^2 by positivity)
  have hf := mul_le_mul_of_nonneg_right hd (show 0 ≤ D^2*(s+|x|)^2 by positivity)
  have hg := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ d*D^2 by positivity)
  linarith only [ha,hb,hc,hf,hg,show 0 ≤ D^2*(s+|x|)^2 by positivity]

end Strip

end Kpz.Profile.Cut.Jet
