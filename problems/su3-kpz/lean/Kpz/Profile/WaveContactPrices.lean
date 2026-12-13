module

public import Kpz.Profile.WaveAngleLift
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Error budget for one fusion channel

Choose the strip height so that the distance to one is the inverse
four-hundredth power of the scale. The angular contribution then
depends on the scale through its logarithm. A separate estimate for
large momentum pays one more logarithm but has no factor of d.
-/

@[expose] public section
noncomputable section

open Real

namespace Kpz.Profile.Cut.Angle

variable {d N s L R K W : ℝ}

lemma channel_size {m : ℕ} (hd : 10^250 ≤ d) (hm : 80000 ≤ m)
    (hn : (2*d)^m ≤ N) :
    10^8 ≤ N ∧ 500 ≤ log (2*d) ∧ 80000*log (2*d) ≤ log N := by
  have hd₀ : 1 ≤ d := by linarith only [hd]
  have hd₁ : 0 < d := by linarith only [hd₀]
  have hs : 2*d ≤ N := (le_self_pow₀ (by linarith only [hd₀] : 1 ≤ 2*d)
    (show m ≠ 0 by omega)).trans hn
  have hk : 500 ≤ log (2*d) := by
    refine le_trans ?_ (log_le_log (by positivity : (0:ℝ) < 10^250) (show 10^250 ≤ 2*d by
      linarith only [hd,hd₁]))
    rw [log_pow,log_ten_eq]
    norm_num
    linarith only [log_two_gt_d9,log_five_gt_d9]
  have h := log_le_log (by positivity : 0 < (2*d)^m) hn
  rw [log_pow] at h
  exact ⟨by linarith only [hs,hd],hk,
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm)
      (show 0 ≤ log (2*d) by linarith only [hk])).trans h⟩

lemma channel_width (hs : 2 ≤ s)
    (hR : 40000000 ≤ log N) (h : s^8 ≤ N^9) :
    1 ≤ log (2*s) ∧ log (2*s) ≤ 114/100*log N := by
  have hp : 0 < s := by linarith
  have h' := log_le_log (by positivity : 0 < s^8) h
  rw [log_pow,log_pow] at h'
  norm_num at h'
  rw [log_mul (by norm_num) hp.ne']
  constructor
  · linarith only [log_two_gt_d9,log_le_log (by norm_num : (0:ℝ) < 2) hs]
  linarith only [hR,h',log_two_lt_d9]

lemma channel_radius (hd : 1 ≤ d) (hR : 40000000 ≤ R)
    (hk : 80000*log (2*d) ≤ R) (hl : 1 ≤ L) (hu : L ≤ 114/100*R) :
    log (1/(10*d*L)^10)^2 ≤ (R/7300)^2 := by
  have hd' : 0 < d := by linarith only [hd]
  have hl' : 0 < L := by linarith only [hl]
  have he := log_le_sub_one_of_pos (show 0 < 5*L/10^8 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_ten_eq] at he
  norm_num at he
  have ha : log (5*L) ≤ R/10^6 := by
    linarith only [hR,hu,he,log_two_lt_d9,log_five_lt_d9]
  have hb : 0 ≤ log (10*d*L) :=
    log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) hl)
  have hc : 10*log (10*d*L) ≤ R/7300 := by
    rw [show 10*d*L = (2*d)*(5*L) by ring,log_mul (by positivity) (by positivity)]
    linarith only [hk,ha,hR]
  rw [one_div,log_inv,neg_sq,log_pow]
  norm_num
  exact pow_le_pow_left₀ (by positivity) hc _


/-- Coefficient of the sum of the angular defect and the cosine error. -/
def angularPrice (d K L W M : ℝ) :=
  10^16*d*K*L*(L+W^2/12+42/100*M) + 10^9*L*(L+M)*M

lemma angularPrice_nonneg {M : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hm : 0 ≤ M) (W : ℝ) : 0 ≤ angularPrice d K L W M := by
  unfold angularPrice
  positivity

lemma channel_price (hd : 10^10 ≤ d) (hk : 1 ≤ K)
    (hL : 1 ≤ L) (hR : 1 ≤ R) (hu : L ≤ 114/100*R) (hw : W^2 ≤ (R/7300)^2) :
    angularPrice d K L W (400*R) + 30000000*d*L ≤
      3*10^18*K*R^2*(1+R/10^11)*d := by
  have hd₀ : 0 < d := by linarith
  have hK₀ : 0 < K := by linarith
  have hL₀ : 0 < L := by linarith
  have hR₀ : 0 < R := by linarith
  have hDK : 10^10 ≤ d*K := hd.trans (le_mul_of_one_le_right hd₀.le hk)
  have hi : 10^16*d*K*L*(L+W^2/12+42/100*(400*R)) ≤
      195*10^16*d*K*R^2*(1+R/10^11) := calc
    _ ≤ 10^16*d*K*(114/100*R)*(114/100*R+(R/7300)^2/12+42/100*(400*R)) := by gcongr
    _ ≤ _ := by linarith only [show 0 ≤ d*K*R^2 by positivity,
      show 0 ≤ d*K*R^3 by positivity]
  have ho : 10^9*L*(L+400*R)*(400*R) ≤ 10^5*d*K*R^3 := calc
    _ ≤ 10^9*(114/100*R)*(114/100*R+400*R)*(400*R) := by gcongr
    _ ≤ 10^5*10^10*R^3 := by linarith only [show 0 ≤ R^3 by positivity]
    _ ≤ 10^5*(d*K)*R^3 := by gcongr
    _ = _ := by ring
  have hv : 30000000*d*L ≤ 10^8*d*K*R^2 := calc
    _ ≤ 30000000*d*(114/100*R) := by gcongr
    _ ≤ 10^8*d*1*R^2 := by
      have hx := mul_le_mul_of_nonneg_left (le_self_pow₀ hR (by decide : 2 ≠ 0)) hd₀.le
      linarith only [hx,mul_nonneg hd₀.le hR₀.le]
    _ ≤ _ := by gcongr
  unfold angularPrice
  linarith only [hi,ho,hv,show 0 ≤ d*K*R^2 by positivity,show 0 ≤ d*K*R^3 by positivity]

lemma channel_transfer {x u : ℝ} (hs : 1 ≤ s) :
    (s+|u|)^2 ≤ (s+|x|)^2*(1+|u-x|)^4 ∧
    (s+max |u| |x|)^2*|u-x|^2 ≤ (s+|x|)^2*(1+|u-x|)^4 := by
  have hs' : 0 < s := by linarith
  have ha : |u| ≤ |u-x|+|x| := by simpa using abs_add_le (u-x) x
  have hb : s+max |u| |x| ≤ (s+|x|)*(1+|u-x|) := by
    have h := le_mul_of_one_le_left (abs_nonneg (u-x))
      (show 1 ≤ s+|x| by linarith [abs_nonneg x])
    have hx : max |u| |x| ≤ |u-x|+|x| := max_le ha (le_add_of_nonneg_left (abs_nonneg _))
    linarith only [hx,h]
  have hc := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow] at hc
  constructor
  · refine (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (le_max_left |u| |x|) s) 2).trans (hc.trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right
      (abs_nonneg (u-x))) (by decide : 2 ≤ 4)) (sq_nonneg _)
  calc
    _ ≤ (s+|x|)^2*(1+|u-x|)^2*(1+|u-x|)^2 := by gcongr; linarith
    _ = _ := by ring
end Kpz.Profile.Cut.Angle
