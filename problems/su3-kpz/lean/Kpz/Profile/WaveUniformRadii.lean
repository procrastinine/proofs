module

public import Kpz.Profile.WaveUniformMoments

/-!
# Radii for the three measurements

The radius of the disk balances the angular bound against the first
uncancelled power of the drift. The same estimate applies to consecutive
steps when summing the changes down to the intermediate scale.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d n H R M x u p q c k : ℝ}

structure Disk (n H R : ℝ) : Prop where
  large : 1000 ≤ R
  small : H*R ≤ 1/500
  upper : R ≤ 2*n^(1/5:ℝ)

private lemma disk (h : 0 < H) (hh : H ≤ 1/10^9)
    (hc : c ∈ Icc (1:ℝ) 2) (hp : p ∈ Icc (1/3:ℝ) (2/3))
    (hu : H^(-p) ≤ n^(1/5:ℝ)) : Disk n H (c*H^(-p)) := by
  have h₁ : H ≤ 1 := by linarith only [hh]
  have h₃ : H^(1/3:ℝ) ≤ 1/1000 := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by norm_num) (by norm_num)
    rw [← Real.rpow_mul_natCast h.le]
    norm_num
    norm_num at hh
    exact hh
  refine ⟨?_,?_,mul_le_mul hc.2 hu (by positivity) (by norm_num)⟩
  · have hs := (Real.rpow_le_rpow_of_exponent_ge h h₁ hp.1).trans h₃
    have ht := one_div_le_one_div_of_le (by positivity) hs
    rw [one_div (H^p)] at ht
    rw [Real.rpow_neg h.le]
    exact (show (1000:ℝ) ≤ (H^p)⁻¹ by linarith only [ht]).trans
      (le_mul_of_one_le_left (by positivity) hc.1)
  · have hs := (Real.rpow_le_rpow_of_exponent_ge h h₁
      (show (1:ℝ)/3 ≤ 1 + -p by linarith only [hp.2])).trans h₃
    rw [Real.rpow_add h,Real.rpow_one] at hs
    rw [mul_left_comm]
    exact (mul_le_mul hc.2 hs (by positivity) (by norm_num)).trans (by norm_num)

lemma Disk.initial (hd : Large d) (hn : d ≤ n) (hc : c ∈ Icc (1:ℝ) 2)
    (hp : p ∈ Icc (1/3:ℝ) (2/3)) : Disk n (longStep d) (c*(longStep d)^(-p)) := by
  apply disk hd.shift_range.1 hd.shift_range.2 hc hp
  rw [longStep,← Real.rpow_mul hd.positive.le]
  exact (Real.rpow_le_rpow_of_exponent_le hd.one
    (show -(1/27:ℝ)* -p ≤ 1/5 by linarith only [hp.2])).trans
    (Real.rpow_le_rpow hd.positive.le hn (by norm_num))

lemma Disk.next (hn : Large n) (hv : middleStep n ≤ H) (hh : H ≤ 1/10^9) :
    Disk n H (1*H^(-(2/5:ℝ))) := by
  have hn₀ := hn.positive
  have hv₀ : 0 < middleStep n := by unfold middleStep; positivity
  apply disk (hv₀.trans_le hv) hh (by norm_num) (by norm_num)
  apply (Real.rpow_le_rpow_of_nonpos hv₀ hv (by norm_num : -(2/5:ℝ) ≤ 0)).trans
  rw [middleStep,← Real.rpow_mul hn₀.le]
  norm_num

lemma Disk.blocks (hr : Disk n H R) (hn : Large n) (hv : middleStep n ≤ u)
    (hk : k ≤ 100) : k*R^2/u ≤ n/100 := by
  have hn₀ := hn.positive
  have hv₀ : 0 < middleStep n := by unfold middleStep; positivity
  rw [div_le_iff₀ (hv₀.trans_le hv)]
  refine (mul_le_mul hk (pow_le_pow_left₀ (by linarith only [hr.large]) hr.upper 2)
    (sq_nonneg R) (by norm_num)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ n/100))
  rw [mul_pow,← Real.rpow_mul_natCast hn₀.le,middleStep]
  have hb := hn.power 5 (a:=1/10) (by norm_num) (by norm_num)
  have hm := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ n^((1/5:ℝ)*(2:ℕ)) by positivity)
  rw [← Real.rpow_add hn₀,show (1/10:ℝ)+(1/5:ℝ)*(2:ℕ) = 1 + -(1/2) by norm_num,
    Real.rpow_add hn₀,Real.rpow_one] at hm
  push_cast at hm ⊢
  linarith only [hm,show 0 ≤ n^((1/5:ℝ)*2) by positivity]

lemma price {w : Weights} {j : ℕ} {a : ℝ} (h : 0 < H) (hc : 0 < c) (hk : 0 < k)
    (hm : 0 < M) (he : R = c*H^(-p)) (hb : M ≤ k*R^2/H^q)
    (hp : j - p*(j+3) = 0) (ha : w.drift (H*R) ≤ a*(H*R)^j) :
    1.275*(log M+16)/R + R^2*w.drift (H*R) ≤ H^p *
      (1.275/c*((q+2*p)*(-log H)+log (k*c^2)+16) + a*c^(j+2)) := by
  subst R
  have hl := Real.log_le_log hm hb
  rw [mul_pow, ← mul_assoc,Real.log_div (by positivity) (by positivity),
     Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow h,
     Real.log_rpow h] at hl
  push_cast at hl
  rw [mul_add (H^p)]
  refine add_le_add ?_ ?_
  · rw [Real.rpow_neg h.le,← div_eq_mul_inv,div_div_eq_mul_div,mul_comm (H^p)]
    have he : log M+16 ≤ (q+2*p)*(-log H)+log (k*c^2)+16 := by linarith only [hl]
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
        (by norm_num : (0:ℝ) ≤ 1.275)) (by positivity : 0 ≤ H^p)) hc.le)
      (by apply le_of_eq; ring)
  · refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
    have hh : H^j * ((H^(-p))^(j+2)) = H^p := by
      rw [← Real.rpow_mul_natCast h.le,← Real.rpow_natCast,← Real.rpow_add h]
      push_cast
      congr 1
      linarith only [hp]
    rw [← hh,pow_add,pow_add c,mul_pow,mul_pow,mul_pow]
    apply le_of_eq
    ring

end Kpz.Profile.UniformColour.Certificate.Angular
