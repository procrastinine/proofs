module

public import Kpz.Profile.WaveUniformShort

/-!
# Comparing clocks at arbitrary positive steps

The positive power of the step shrinks geometrically under halving
while both negative powers increase geometrically. Their signed
difference pays for each transition, leaving only the two endpoints
and a final interval of comparable length.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

open MeasureTheory
open scoped ENNReal

namespace Segment

variable {d H h t s l : ℝ} {e : ℝ → ℝ}

private lemma fourth : 10/9 ≤ (2:ℝ)^(1/4:ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (1/4:ℝ)*(↑(4:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  norm_num

private lemma decay (hh : 0 < h) : (h/2)^(1/4:ℝ) ≤ 9/10*h^(1/4:ℝ) := by
  rw [Real.div_rpow hh.le (by norm_num),div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left fourth (show 0 ≤ h^(1/4:ℝ) by positivity)]

private lemma growth {r : ℝ} (hr : 1/4 ≤ r) (hh : 0 < h) :
    11/10*h^(-r) ≤ (h/2)^(-r) := by
  have he := fourth.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr)
  rw [Real.div_rpow hh.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ h^(-r)),
    show 0 ≤ h^(-r) by positivity]

private lemma faster (hd : 0 < d) (hh : 0 < h) :
    11/10*error d h ≤ error d (h/2) := by
  unfold error
  linarith only [mul_le_mul_of_nonneg_left (growth (by norm_num : (1:ℝ)/4 ≤ 13/32) hh)
      (by positivity : 0 ≤ d^(-(1/2:ℝ))),
    mul_le_mul_of_nonneg_left (growth (by norm_num : (1:ℝ)/4 ≤ 1/2) hh)
      (by positivity : 0 ≤ d^(-(3/4:ℝ)))]

lemma reverse (hd : 0 < d) (hh : 0 < h) (hu : h ≤ H) : error d H ≤ error d h := by
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hh hu (by norm_num)) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hh hu (by norm_num)) (by positivity))

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}

private def distance (D : Cut Ω) (h H : ℝ) := lpNorm (D.shifted h-D.shifted H) 2 D.ν

private lemma triangle (hf : D.Finite) (hh : 0 < h) (hh' : h ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) :
    distance D h H ≤ distance D h t + distance D t H := by
  have hm := (hf.2 _ ht ht' 0).sub (hf.2 _ hh hh' 0)
  rw [sub_sub_sub_cancel_left] at hm
  unfold distance
  rw [← sub_add_sub_cancel (D.shifted h) (D.shifted t) (D.shifted H)]
  exact lpNorm_add_le hm (by norm_num)

private def budget (d h : ℝ) := 10^8 * log (2*d) * (h^(1/4:ℝ)-error d h)

private lemma budget_step (hd : Large d) (hh : 0 < h) :
    10^7 * log (2*d) * (h^(1/4:ℝ)+error d h) ≤ budget d h - budget d (h/2) := by
  have hl : 0 ≤ log (2*d) := Real.log_nonneg (by linarith only [hd.ten])
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left (decay hh) hl,
    mul_le_mul_of_nonneg_left (faster hd.positive hh) hl]

private lemma chain (hf : D.Finite) (hs : ShortLaw D d) (hd : Large d)
    (hH : 0 < H) (hu : H ≤ 1) (n : ℕ) :
    distance D (Clock.width H n) H ≤ budget d H - budget d (Clock.width H n) := by
  induction n with
  | zero => simp [distance,Clock.width]
  | succ n ih =>
    have hx := Clock.width_bounds hH n
    have he : Clock.width H (n+1) = Clock.width H n/2 := by
      simp [Clock.width,pow_succ]
      ring
    rw [he]
    have hp := half_pos hx.1
    have hm := half_le_self hx.1.le
    have ht := hx.2.trans hu
    have hh := hs.comparable hd hp hm ht le_rfl
    have hg : distance D (Clock.width H n/2) (Clock.width H n) ≤
        budget d (Clock.width H n) - budget d (Clock.width H n/2) :=
      hh.trans (budget_step hd hx.1)
    refine (triangle hf hp (hm.trans ht) hx.1 ht).trans ?_
    linarith only [hg,ih]

/-- The comparison for arbitrary steps. -/
theorem ShortLaw.between (hs : ShortLaw D d) (hf : D.Finite) (hd : Large d)
    (hh : 0 < h) (hh' : h ≤ H) (hu : H ≤ 1) :
    lpNorm (D.shifted h - D.shifted H) 2 D.ν ≤
      10^10*log (2*d)*(H^(1/4:ℝ)+d^(-(1/2:ℝ))*h^(-(13/32:ℝ))+d^(-(3/4:ℝ))*h^(-(1/2:ℝ))) := by
  have hH := hh.trans_le hh'
  obtain ⟨n,hn,hn'⟩ := Clock.envelope hH hh hh'
  have hx := Clock.width_bounds hH n
  have hl : 0 ≤ log (2*d) := Real.log_nonneg (by linarith only [hd.ten])
  have he := error_pos hd.positive hH
  have he' := error_pos hd.positive hh
  have hr := reverse hd.positive hh hn'
  have hx₀ := hx.1
  have hi := hs.comparable hd hh hn' (hx.2.trans hu) hn
  refine (triangle hf hh (hh'.trans hu) hx.1 (hx.2.trans hu)).trans
    ((add_le_add hi (chain hf hs hd hH hu n)).trans ?_)
  rw [add_assoc (H^(1/4:ℝ)),← error]
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left hr hl,mul_nonneg hl he.le,
    mul_nonneg hl he'.le,mul_nonneg hl (by positivity : 0 ≤ H^(1/4:ℝ)),
    mul_nonneg hl (by positivity : 0 ≤ Clock.width H n ^ (1/4:ℝ))]

end Segment

end Kpz.Profile.UniformColour.Certificate
