import Kpz.Defs

/-!
# Elementary estimates on the explicit quantities

`0 ≤ ρ_d < 1`; `0 ≤ p_s ≤ 1`, `p_s ≤ 16/s²`; `0 ≤ α_n ≤ n p_s ≤ 16n/s²` (introduction of sec:current).
-/

noncomputable section

open Real

namespace Kpz

lemma abs_cd_lt_one (d : ℕ) (hd : 2 ≤ d) : |cd d| < 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold cd
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < d + 1), div_lt_one (by linarith)]
  rw [abs_lt]; constructor <;> linarith

lemma rho_nonneg (d : ℕ) : 0 ≤ rho d := by unfold rho; positivity

lemma rho_lt_one (d : ℕ) (hd : 2 ≤ d) : rho d < 1 := by
  unfold rho; linarith [abs_cd_lt_one d hd]

lemma rho_pos (d : ℕ) : 0 < rho d := by unfold rho; positivity

lemma ps_nonneg (d s : ℕ) : 0 ≤ ps d s := by unfold ps; positivity

private lemma aux_s (d s : ℕ) (hs : 1 ≤ s) :
    16 * (s : ℝ) * ((s : ℝ) + d) ≤ 16 * ((d : ℝ) + 1) * (s : ℝ) ^ 2 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : (s : ℝ) + d ≤ ((d : ℝ) + 1) * s := by nlinarith
  nlinarith

private lemma aux_sq (s : ℕ) : 16 * (s : ℝ) ^ 2 ≤ ((s : ℝ) + 1) ^ 4 := by
  have h3 : 4 * (s : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg ((s : ℝ) - 1)]
  have h0 : (0 : ℝ) ≤ 4 * s := by positivity
  nlinarith [mul_le_mul h3 h3 h0 (by positivity)]

lemma ps_le_one (d s : ℕ) (hs : 1 ≤ s) : ps d s ≤ 1 := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold ps
  rw [div_le_one (by positivity)]
  nlinarith [aux_s d s hs, aux_sq s, mul_le_mul_of_nonneg_left (aux_sq s)
    (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)]

lemma ps_le_sixteen_div (d s : ℕ) (hs : 1 ≤ s) : ps d s ≤ 16 / (s : ℝ) ^ 2 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold ps
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (s : ℝ) ^ 4 ≤ ((s : ℝ) + 1) ^ 4 := by gcongr; linarith
  have h1 := aux_s d s hs
  have : 16 * (s : ℝ) * ((s : ℝ) + d) * (s : ℝ) ^ 2
      ≤ 16 * ((d : ℝ) + 1) * (s : ℝ) ^ 2 * (s : ℝ) ^ 2 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1))]

lemma alpha_nonneg (d s n : ℕ) (hs : 1 ≤ s) : 0 ≤ alpha d s n := by
  unfold alpha
  have h0 : 0 ≤ 1 - ps d s := by linarith [ps_le_one d s hs]
  have h1 : 1 - ps d s ≤ 1 := by linarith [ps_nonneg d s]
  have : (1 - ps d s) ^ n ≤ 1 := pow_le_one₀ h0 h1
  linarith

lemma alpha_le (d s n : ℕ) (hs : 1 ≤ s) : alpha d s n ≤ 16 * n / (s : ℝ) ^ 2 := by
  have hb : 1 + (n : ℝ) * (-ps d s) ≤ (1 + -ps d s) ^ n :=
    one_add_mul_le_pow (by linarith [ps_le_one d s hs]) n
  have hp := ps_le_sixteen_div d s hs
  have h3 : (n : ℝ) * ps d s ≤ n * (16 / (s : ℝ) ^ 2) := by gcongr
  have e : 1 + -ps d s = 1 - ps d s := by ring
  rw [e] at hb
  have e2 : 16 * (n : ℝ) / (s : ℝ) ^ 2 = n * (16 / (s : ℝ) ^ 2) := by ring
  unfold alpha
  rw [e2]
  linarith

lemma gam_nonneg (d s : ℕ) : 0 ≤ gam d s := by unfold gam; positivity

end Kpz
