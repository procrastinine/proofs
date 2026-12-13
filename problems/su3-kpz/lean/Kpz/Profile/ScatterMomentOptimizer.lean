import Kpz.Profile.ScatterMomentGain
import Kpz.Profile.ScatterMomentPeak

/-!
# Optimal parameters for the two-row optical bound

For each nonnegative rapidity ratio the optimal scale solves a cubic.
A weighted mean inequality then determines the rapidity ratio, and the
best rectangular height is again the integer part of half the dimension.
-/

noncomputable section
open Real

namespace Kpz.Profile.Optical

def mixedScale (r : ℝ) := (r/(2*(r^2+1/4)^2))^(1/3:ℝ)

def peakRapidity (c : ℝ) := √(peakSquare c) / 2

def peakGain (c : ℝ) := mixedGain c (peakRapidity c) (mixedScale (peakRapidity c))

lemma lossRatio_nonneg {c : ℝ} (hc : 0 < c) (r : ℝ) : 0 ≤ lossRatio c r := by
  unfold lossRatio
  positivity

lemma lossRatio_mono {c c' : ℝ} (hc : 0 < c) (hcc : c ≤ c') (r : ℝ) :
    lossRatio c r ≤ lossRatio c' r := by
  have hc' := hc.trans_le hcc
  unfold lossRatio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination 16*r^4*hcc

lemma mixedScale_cube {r : ℝ} (hr : 0 ≤ r) :
    mixedScale r ^ 3 = r/(2*(r^2+1/4)^2) := by
  unfold mixedScale
  rw [←Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma mixedScale_max {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (A : ℝ) :
    mixedGain c r A ≤ mixedGain c r (mixedScale r) := by
  let V := r^2+1/4
  let B := mixedScale r
  have hv : 0 < V := by unfold V; positivity
  have h : r = 2*V^2*B^3 := by
    rw [show B^3 = r/(2*V^2) from mixedScale_cube hr,mul_div_cancel₀ _ (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (lossRatio_nonneg hc r)
  change 4*r*A/V-2*V*A^4 ≤ 4*r*B/V-2*V*B^4
  rw [h]
  apply le_of_sub_nonneg
  have he : 4*(2*V^2*B^3)*B/V-2*V*B^4-(4*(2*V^2*B^3)*A/V-2*V*A^4) =
      2*V*(A-B)^2*((A+B)^2+2*B^2) := by
    field_simp
    ring
  rw [he]
  positivity

lemma mixedScale_value {c r : ℝ} (hr : 0 ≤ r) :
    mixedGain c r (mixedScale r) =
      3*r*mixedScale r/(r^2+1/4) * lossRatio c r := by
  unfold mixedGain
  dsimp only
  rw [show mixedScale r ^ 4 = mixedScale r ^ 3 * mixedScale r by ring,mixedScale_cube hr]
  have hv : 0 < r^2+1/4 := by positivity
  congr 1
  field_simp
  ring

lemma mixedScale_value_cube {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    let y := 4*r^2
    mixedGain c r (mixedScale r) ^ 3 = 864*c^3*(y^5/((1+y)^5*(y+c)^3)) := by
  intro y
  have hv : 0 < r^2+1/4 := by positivity
  have he : 1+y = 4*(r^2+1/4) := by unfold y;ring
  rw [mixedScale_value hr,mul_pow,div_pow,mul_pow,mixedScale_cube hr,he]
  unfold y lossRatio
  field_simp
  ring

lemma peakRapidity_pos (c : ℝ) : 0 < peakRapidity c :=
  half_pos (Real.sqrt_pos.mpr (peakSquare_pos c))

theorem peakGain_cube {c : ℝ} (hc : 0 < c) :
    let x := peakSquare c
    peakGain c ^ 3 = 864*c^3*(x^5/((1+x)^5*(x+c)^3)) := by
  have h : 4*peakRapidity c^2 = peakSquare c := by
    rw [peakRapidity,div_pow,Real.sq_sqrt (peakSquare_pos c).le]
    ring
  rw [peakGain,mixedScale_value_cube hc (peakRapidity_pos c).le,h]

theorem mixedGain_le_peak {c : ℝ} (hc : 0 < c) (r A : ℝ) :
    mixedGain c r A ≤ peakGain c := by
  have hp (r A : ℝ) (hr : 0 ≤ r) : mixedGain c r A ≤ peakGain c := by
    refine (mixedScale_max hc hr A).trans ?_
    apply (show Odd (3:ℕ) by decide).strictMono_pow.le_iff_le.mp
    rw [mixedScale_value_cube hc hr,peakGain_cube hc]
    exact mul_le_mul_of_nonneg_left (peak_max hc (by positivity)) (by positivity)
  rcases le_total 0 r with h|h
  · exact hp r A h
  · rw [show mixedGain c r A = mixedGain c (-r) (-A) by unfold mixedGain lossRatio;ring]
    exact hp _ _ (neg_nonneg.mpr h)

theorem peakGain_mono {c c' : ℝ} (hc : 0 < c) (hcc : c ≤ c') :
    peakGain c ≤ peakGain c' := by
  let r := peakRapidity c
  have hr : 0 < r := peakRapidity_pos c
  have ha : 0 < mixedScale r := by unfold mixedScale; positivity
  refine le_trans ?_ (mixedGain_le_peak (hc.trans_le hcc) r (mixedScale r))
  change mixedGain c r (mixedScale r) ≤ _
  rw [mixedScale_value hr.le,mixedScale_value hr.le]
  exact mul_le_mul_of_nonneg_left (lossRatio_mono hc hcc r) (by positivity)

theorem mixedGain_max {d a : ℕ} (hd : 2 ≤ d) (ha₁ : 1 ≤ a) (ha : a < d) (r A : ℝ) :
    mixedGain (varianceRatio d a) r A ≤ peakGain (varianceRatio d (d/2)) :=
  (mixedGain_le_peak (varianceRatio_pos hd ha₁ ha) _ _).trans
    (peakGain_mono (varianceRatio_pos hd ha₁ ha) (varianceRatio_max hd a))

theorem peakGain_uniform {c : ℝ} (hc : 1/4 ≤ c) : 3/5 ≤ peakGain c := by
  refine le_trans ?_ (peakGain_mono (by norm_num) hc)
  refine le_trans ?_ (mixedGain_le_peak (by norm_num : 0 < (1:ℝ)/4) (1/2) 1)
  norm_num [mixedGain,lossRatio]

end Kpz.Profile.Optical
