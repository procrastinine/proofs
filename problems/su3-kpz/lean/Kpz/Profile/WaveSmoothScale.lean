module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Choosing the rapidity window and the approach to fusion

On the small momentum interval it is possible to make the reciprocal
window length of the same order as the translation multiplier, up to
an error of order N⁻¹⁰⁰. A fixed power in the distance to fusion then
dominates both the number of intervals and the polynomial loss in the
second moment.
-/

@[expose] public section
noncomputable section

open Real Filter Set
open scoped Topology

namespace Kpz.Profile.Cut.Smear

variable {c C N s D M : ℝ}

lemma rapidity_window (hN : 1 ≤ N) (hc : 0 < c) (hc' : c ≤ 1) (hD : 0 ≤ D)
    (he : (D+N^(-100:ℝ))*(6*N) ≤ c) :
    ∃ M : ℕ, 2 ≤ (M:ℝ) ∧ (M:ℝ) ≤ N^(100:ℝ) ∧
      (M:ℝ)⁻¹^2 ≤ 32/c^2 * (N^(-125:ℝ)+D^2) ∧
      ∀ s : ℝ, 1 ≤ s → s ≤ 3*N → D^2 ≤ c/(s+M)^2 := by
  have hn := zero_lt_one.trans_le hN
  let e := D+N^(-100:ℝ)
  have he₀ : 0 < e := by unfold e; positivity
  let R := c/(2*e)
  have hs : 3*N ≤ R := (le_div_iff₀ (by positivity : 0 < 2*e)).mpr
    ((show 3*N*(2*e) = (D+N^(-100:ℝ))*(6*N) by unfold e; ring).le.trans he)
  have hr : R ≤ N^(100:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*e)).mpr
    have h := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left hD : N^(-100:ℝ) ≤ e) (show 0 ≤ N^(100:ℝ) by positivity)
    rw [← Real.rpow_add hn,add_neg_cancel,Real.rpow_zero] at h
    linarith
  let M := ⌊R⌋₊
  have hM : (M:ℝ) ≤ R := Nat.floor_le (by linarith)
  have hm : R < M+1 := Nat.lt_floor_add_one R
  have hM₁ : 2 ≤ (M:ℝ) := by linarith
  have hM₀ : 0 < (M:ℝ) := by linarith
  refine ⟨M,hM₁,hM.trans hr,?_,?_⟩
  · have h : c ≤ 2*(M:ℝ)*(2*e) :=
      (div_le_iff₀ (by positivity : 0 < 2*e)).mp (show R ≤ 2*(M:ℝ) by linarith)
    have hi : (M:ℝ)⁻¹ ≤ 4*e/c := by
      rw [inv_eq_one_div,div_le_div_iff₀ hM₀ hc]
      linarith
    have hd : (N^(-100:ℝ))^2 ≤ N^(-125:ℝ) := by
      rw [← Real.rpow_mul_natCast hn.le]
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hk : e^2 ≤ 2*(N^(-125:ℝ)+D^2) := by
      unfold e
      nlinarith [sq_nonneg (D - N^(-100:ℝ))]
    refine (pow_le_pow_left₀ (by positivity) hi 2).trans ?_
    rw [div_pow,mul_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  intro s hs₁ hs₂
  have h : (s+M)*e ≤ c := by
    have h₁ : s+M ≤ 2*R := by linarith
    have h₂ : 2*R*e = c := by unfold R; field_simp
    exact (mul_le_mul_of_nonneg_right h₁ he₀.le).trans_eq h₂
  have h₁ : D*(s+M) ≤ c := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (by linarith : 0 ≤ s+M)).trans h
  rw [le_div_iff₀ (pow_pos (by linarith : 0 < s+M) _),← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg hD (by linarith)) h₁ 2).trans (by nlinarith)

lemma windows_eventually (hc : 0 < c) :
    ∀ᶠ N : ℝ in atTop, ∀ D, D ≤ N^(-2+1/10:ℝ) → (D+N^(-100:ℝ))*(6*N) ≤ c := by
  have ht : Tendsto (fun N : ℝ => 12*N^(-(9/10):ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0:ℝ) < 9/10 by norm_num)).const_mul 12
  filter_upwards [eventually_ge_atTop 1,ht.eventually (ge_mem_nhds hc)] with N hN hh D hD
  have hn := zero_lt_one.trans_le hN
  have h₁ : N^(-100:ℝ) ≤ N^(-2+1/10:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have h₂ : N^(-2+1/10:ℝ)*N = N^(-(9/10):ℝ) := by
    rw [← Real.rpow_add_one hn.ne']
    norm_num
  change 12*N^(-(9/10):ℝ) ≤ c at hh
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add hD h₁) hn.le]

lemma fusion_parameter (hN : 2 ≤ N) :
    0 < N^(-10000:ℝ) ∧ N^(-10000:ℝ) ≤ 1 ∧
    1/2 ≤ 1 - (N^(-10000:ℝ))^24 ∧ 1-(N^(-10000:ℝ))^24 ∈ Ico (0:ℝ) 1 := by
  have hn : 1 ≤ N := by linarith
  have hn' : 0 < N := by linarith
  have h₀ : 0 < N^(-10000:ℝ) := by positivity
  have h : N^(-10000:ℝ) ≤ 1/2 := by
    refine (Real.rpow_le_rpow_of_exponent_le hn (show (-10000:ℝ) ≤ -1 by norm_num)).trans ?_
    rw [Real.rpow_neg_one,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN
  have h₁ : N^(-10000:ℝ) ≤ 1 := by linarith
  have h₂ := pow_le_of_le_one h₀.le h₁ (by decide : (24:ℕ) ≠ 0)
  have h₃ : 0 < (N^(-10000:ℝ))^24 := by positivity
  exact ⟨h₀,h₁,by linarith,by constructor <;> linarith⟩

end Kpz.Profile.Cut.Smear
