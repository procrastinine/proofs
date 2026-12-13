module

public import Kpz.Profile.WaveSquareContinuation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Drift cancellation for the two complex stretches

At a square of side l the angular scale is the inverse cube root h of l.
The two drifts individually have order 1/h. Their difference is bounded
uniformly in l on both spectral windows.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Kpz.Profile.UniformColour.Certificate.Square

def past (l : ℝ) (a : ℂ) : ℝ := l * a.im^2

def future (l : ℝ) (a : ℂ) : ℝ := l * a⁻¹.im^2

def drift (l : ℝ) (a : ℂ) : ℝ := |past l a - future l a|

def ranks (l : ℝ) (a : ℂ) : ℕ := ⌈16*(1 + (past l a + future l a))⌉₊

variable {u x r h l L n : ℝ} {z : ℂ}

lemma Geometry.cube (hg : Geometry u x) : side u x * step u x ^ 3 = 1 := by
  have hp := hg.side_positive
  rw [step,← Real.rpow_mul_natCast hp.le,show -(1/3:ℝ)*(↑(3:ℕ):ℝ) = -1 by norm_num,
    Real.rpow_neg_one,mul_inv_cancel₀ hp.ne']

lemma Geometry.step_small (hg : Geometry u x) : step u x ≤ 2/10^8 :=
  hg.step_bounds.2.trans (by linarith only [hg.small])

private lemma angular (hz : ‖z‖ ≤ 1) : z.re^2 * |z.im| ≤ 0.385 := by
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply] at hs
  have hh : z.re^2 + |z.im|^2 ≤ 1 := by
    rw [sq_abs]
    nlinarith only [hs,hz,norm_nonneg z]
  have ht := mul_le_mul_of_nonneg_right hh (abs_nonneg z.im)
  have hp := mul_nonneg (sq_nonneg (|z.im|-0.57735))
    (show 0 ≤ |z.im|+1.1547 by positivity)
  linarith only [ht,hp,(Complex.abs_im_le_norm z).trans hz]

private lemma offset (hr : 0 < r) (hr' : r ≤ 6.4) (hh : 0 < h) (hh' : h ≤ 2/10^8)
    (hz : ‖z‖ ≤ 1) : |2*(r*h)*z.im| ≤ 0.001 := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*(r*h))]
  apply (mul_le_of_le_one_right (by positivity) ((Complex.abs_im_le_norm z).trans hz)).trans
  linarith only [mul_le_mul hr' hh' hh.le (by norm_num)]

private lemma exp_error {y : ℝ} (hy : |y| ≤ 0.001) : |exp y - 1| ≤ 1.001 * |y| := by
  have he := Real.norm_exp_sub_one_sub_id_le (x:=y) (by rw [Real.norm_eq_abs]; linarith only [hy])
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at he
  have ht := abs_sub_le (exp y-1) y 0
  rw [sub_zero,sub_zero] at ht
  linarith only [he,ht,mul_le_mul_of_nonneg_left hy (abs_nonneg y)]

lemma exp_difference {y : ℝ} (hy : |y| ≤ 0.001) :
    |exp (-y)-exp y| ≤ 2.002*|y| ∧ exp (-y)+exp y ≤ 2.01 := by
  have hp := exp_error hy
  have hn := exp_error (y:=-y) (by rwa [abs_neg])
  rw [abs_neg] at hn
  constructor
  · have ht := abs_sub_le (exp (-y)) 1 (exp y)
    rw [abs_sub_comm 1] at ht
    linarith only [ht,hn,hp]
  linarith only [hy,(abs_le.mp hn).2,(abs_le.mp hp).2]

lemma past_eq (l t : ℝ) (z : ℂ) :
    past l (spectral t z) = l * sin (t*z.re)^2 * exp (-(2*t*z.im)) := by
  rw [past,spectral,Complex.neg_im,neg_sq,Complex.exp_im,mul_pow,pow_two (exp _),
    ← Real.exp_add]
  simp [Complex.mul_re,Complex.mul_im]
  ring_nf

lemma future_eq (l t : ℝ) (z : ℂ) :
    future l (spectral t z) = l * sin (t*z.re)^2 * exp (2*t*z.im) := by
  rw [future,spectral,inv_neg,← Complex.exp_neg,Complex.neg_im,neg_sq,Complex.exp_im,
    mul_pow,pow_two (exp _),← Real.exp_add]
  simp [Complex.mul_re,Complex.mul_im]
  ring_nf

private lemma trig (t : ℝ) (z : ℂ) : sin (t*z.re)^2 ≤ t^2*z.re^2 := by
  rw [← mul_pow,← sq_abs (sin _),← sq_abs (t*z.re)]
  exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs _

/-- A spectral point with a uniformly bounded drift and rank count. -/
structure Narrow (l h r : ℝ) (a : ℂ) : Prop where
  drift_bound : drift l a ≤ 1.55*r^3
  rank_bound : (ranks l a:ℝ) ≤ 33*r^2/h

theorem narrow (hl : 0 < l) (hh : 0 < h) (hh' : h ≤ 2/10^8) (hc : l*h^3 = 1)
    (hr : 2 ≤ r) (hr' : r ≤ 6.4) (hz : ‖z‖ ≤ 1) : Narrow l h r (spectral (r*h) z) := by
  have hr₀ : 0 < r := lt_of_lt_of_le (by norm_num) hr
  obtain ⟨ha,ht⟩ := exp_difference (offset hr₀ hr' hh hh' hz)
  have hp := mul_le_mul_of_nonneg_left (trig (r*h) z) hl.le
  constructor
  · rw [drift,past_eq,future_eq,← mul_sub,abs_mul,abs_of_nonneg (by positivity :
      0 ≤ l*sin (r*h*z.re)^2)]
    refine (mul_le_mul hp ha (abs_nonneg _) (by positivity)).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*(r*h)),
      show l*((r*h)^2*z.re^2)*(2.002*(2*(r*h)*|z.im|)) =
        (4.004*r^3)*(l*h^3)*(z.re^2*|z.im|) by ring,hc,mul_one]
    exact (mul_le_mul_of_nonneg_left (angular hz) (by positivity :
      0 ≤ 4.004*r^3)).trans (by linarith only [show 0 ≤ r^3 by positivity])
  · have he : past l (spectral (r*h) z) + future l (spectral (r*h) z) ≤
        2.01*r^2/h := by
      rw [past_eq,future_eq,← mul_add]
      refine (mul_le_mul hp ht (by positivity) (by positivity)).trans ?_
      rw [le_div_iff₀ hh,show l*((r*h)^2*z.re^2)*2.01*h =
        (2.01*r^2)*(l*h^3)*z.re^2 by ring,hc,mul_one]
      apply mul_le_of_le_one_right (by positivity)
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) ((Complex.abs_re_le_norm z).trans hz)
    have he₀ : 0 ≤ 16*(1 + (past l (spectral (r*h) z) + future l (spectral (r*h) z))) := by
      unfold past future
      positivity
    apply (Nat.ceil_lt_add_one he₀).le.trans
    rw [le_div_iff₀ hh]
    have hs : 4 ≤ r^2 := by nlinarith only [hr]
    linarith only [(le_div_iff₀ hh).mp he,hs,hh']

lemma Narrow.size {a : ℂ} (ha : Narrow l h r a) (hh : 0 < h) (hh' : h ≤ 2/10^8)
    (hc : l*h^3 = 1) (hr : 2 ≤ r) (hr' : r ≤ 6.4)
    (hL : 10^27 ≤ L) (hl : l ≤ L) (hn : L^9 ≤ n) :
    10^18 * (ranks l a:ℝ)^2 ≤ n := by
  have hL₀ : 1 ≤ L := by linarith only [hL]
  have hr₀ : 0 ≤ r := by linarith only [hr]
  have hl₀ : 0 ≤ l := (nonneg_of_mul_nonneg_left (by rw [hc]; norm_num)
    (pow_pos hh 3))
  have h₀ : 1/h ≤ L := by
    apply le_trans _ hl
    rw [div_le_iff₀ hh]
    have he : h^3 ≤ h := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hh.le (pow_le_one₀ hh.le (by linarith only [hh']))
    exact hc.symm.trans_le (mul_le_mul_of_nonneg_left he hl₀)
  have hb : (ranks l a:ℝ) ≤ 1400*L := by
    apply ha.rank_bound.trans
    rw [show 33*r^2/h = (33*r^2)*(1/h) by ring]
    exact mul_le_mul (by nlinarith only [hr₀,hr']) h₀ (by positivity)
      (by norm_num)
  calc
    _ ≤ 10^18 * (1400*L)^2 := by gcongr
    _ ≤ L^3 := by
      rw [show 10^18 * (1400*L)^2 = (10^18*1400^2)*L^2 by ring,
        show L^3 = L*L^2 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hL]) (sq_nonneg _)
    _ ≤ L^9 := pow_le_pow_right₀ hL₀ (by decide)
    _ ≤ _ := hn

end Kpz.Profile.UniformColour.Certificate.Square
