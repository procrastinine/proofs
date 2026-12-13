module

public import Kpz.Profile.WaveSquareMoment

/-!
# A common large moment for all variation factors

For the short spectral shifts the extreme singular value bound implies a
common moment estimate. A fractional part in the moment exponent is
irrelevant here because the colour count is at least the ninth power
of the length parameter.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {L l : ℝ} {a : ℂ} {m : ℕ}

def cap (L : ℝ) := 10^9 * L^(3/2:ℝ)

lemma cap_pos (hl : 0 < L) : 0 < cap L := by unfold cap; positivity

lemma cap_sq (hl : 0 < L) : (cap L)^2 = 10^18 * L^3 := by
  rw [cap,mul_pow,← Real.rpow_mul_natCast hl.le,show (3/2:ℝ) * (↑(2:ℕ):ℝ) = 3 by norm_num,
    show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num

lemma floor_ge_eight (hL : 10^27 ≤ L) : 8 ≤ ⌊L⌋₊ :=
  Nat.le_floor (by norm_num; linarith only [hL])

lemma length_large (hL : 10^27 ≤ L) (hm : L^9 ≤ m) :
    10^18 * (34*L)^2 ≤ m ∧ L^2 * (34*L) ≤ m := by
  have hl : 1 ≤ L := le_trans (by norm_num) hL
  have he : L^3 ≤ L^9 := pow_le_pow_right₀ hl (by norm_num)
  have hf : L^4 ≤ L^9 := pow_le_pow_right₀ hl (by norm_num)
  have hp : 0 ≤ L^3 := by positivity
  exact ⟨by linarith only [hm,he,mul_le_mul_of_nonneg_right hL (sq_nonneg L),sq_nonneg L],
    by linarith only [hm,hf,mul_le_mul_of_nonneg_right hL hp,hp]⟩

lemma short_moment (hl : 0 < L) (hd : drift l a ≤ 0.41) (hr : (ranks l a:ℝ) ≤ 34*L) :
    momentBound l a ≤ cap L := by
  have he : exp (drift l a) ≤ 2 :=
    Real.le_log_iff_exp_le (by norm_num) |>.mp (by linarith only [hd,Real.log_two_gt_d9])
  unfold momentBound
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2*10^6))
    (Real.rpow_le_rpow (by positivity) hr (by norm_num : (0:ℝ) ≤ 3/2)) (by positivity)
    (by positivity))
  apply (sq_le_sq₀ (by positivity) (cap_pos hl).le).mp
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),cap_sq hl,
    show (3/2:ℝ)*(↑(2:ℕ):ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  ring_nf
  gcongr
  norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {W : ℂ → Ω → Operator m} 

/-- Common power control on a scalar majorant of a matrix factor. -/
abbrev High (ν : Measure Ω) (L : ℝ) (X : Ω → ℝ) : Prop := Control ν ⌊L⌋₊ X (cap L)

lemma Law.high (h : Law ν W l) (hL : 10^27 ≤ L) (hm : L^9 ≤ m) (hl : 0 ≤ l)
    (ha : a ≠ 0) (hd : drift l a ≤ 0.41) (hr : (ranks l a:ℝ) ≤ 34*L) :
    High ν L (extreme ∘ W a) := by
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  obtain ⟨he,hf⟩ := length_large hL hm
  have hk : 10^18*(ranks l a:ℝ)^2 ≤ m := le_trans (by gcongr) he
  have hs : 0 < (ranks l a:ℝ) := by
    apply lt_of_lt_of_le _ (Nat.le_ceil _)
    have hx : 0 ≤ past l a + future l a := by unfold past future; positivity
    linarith
  have hg : L ≤ √(m/(ranks l a:ℝ)) := by
    rw [Real.le_sqrt hp.le (by positivity),le_div_iff₀ hs]
    exact le_trans (by gcongr) hf
  exact ((h.estimate hl ha hk).restrict (Nat.floor_mono hg)).relax (short_moment hp hd hr)

lemma cap_tail (hL : 10^27 ≤ L) : 4 * (2*cap L)^8 ≤ (2:ℝ)^⌊L⌋₊ := by
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hh := cap_pos hl
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,cap,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow hl,
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  have he := Real.log_le_sub_one_of_pos (show 0 < L / 10^3 by positivity)
  rw [Real.log_div hl.ne' (by norm_num),Real.log_pow] at he
  norm_num at he ⊢
  linarith only [he,hL,log_ten_upper,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) ⌊L⌋₊),
    Nat.lt_floor_add_one L]

end Kpz.Profile.UniformColour.Certificate.Square

