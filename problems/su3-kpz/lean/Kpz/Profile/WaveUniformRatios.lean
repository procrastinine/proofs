module

public import Kpz.Profile.WaveUniformRadii

/-!
# Bounds for the three centred ratios

Two measurements give the first ratio. With a third we can cancel
the second moment as well. The last comparison uses the same three
measurements to approximate the phase at a shorter step.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d n H R M x b u r : ℝ}

lemma ratio {A B : Ω → ℂ} (ν : Measure Ω) (ha : Measurable A) (hb : Measurable B)
    (h : ∀ y, ‖B y‖ = 1) :
    lpNorm (1-A/B) 2 ν = lpNorm (A-B) 2 ν := by
  have h₁ : Measurable (1-A/B) := measurable_const.sub (ha.div hb)
  rw [← lpNorm_norm h₁.aestronglyMeasurable, ← lpNorm_norm (ha.sub hb).aestronglyMeasurable]
  congr 1
  funext y
  have hy : B y ≠ 0 := norm_ne_zero_iff.mp ((h y).trans_ne one_ne_zero)
  simp only [Pi.sub_apply,Pi.one_apply,Pi.div_apply]
  rw [show 1-A y/B y = (B y-A y)/B y by field_simp,norm_div,h,div_one,norm_sub_rev]

lemma log_step (hd : Large d) : -log (longStep d) = log d/27 := by
  rw [longStep, Real.log_rpow hd.positive]
  ring

lemma short_range (hd : Large d) :
    (longStep d)^(3/2:ℝ) ∈ Ioc (0:ℝ) (1/10) := by
  have hh := hd.shift_range
  refine ⟨Real.rpow_pos_of_pos hh.1 _,?_⟩
  have hp := Real.rpow_le_rpow_of_exponent_ge hh.1
    (by linarith only [hh.2]) (by norm_num : (1:ℝ) ≤ 3/2)
  rw [Real.rpow_one] at hp
  linarith only [hp,hh.2]

lemma short_eq (hh : 0 < H) : H * H^(3/2:ℝ) = H^(5/2:ℝ) := by
  rw [show (5/2:ℝ) = 1 + 3/2 by norm_num,Real.rpow_add hh,Real.rpow_one]

lemma steps (hd : Large d) (hn : d ≤ n) :
    middleStep n ≤ (longStep d)^(5/2:ℝ) ∧ (longStep d)^(5/2:ℝ) ≤ longStep d := by
  constructor
  · rw [middleStep,longStep,← Real.rpow_mul hd.positive.le]
    exact (Real.rpow_le_rpow_of_nonpos hd.positive hn (by norm_num : -(1/2:ℝ) ≤ 0)).trans
      (Real.rpow_le_rpow_of_exponent_le hd.one (by norm_num))
  · rw [← short_eq hd.shift_range.1]
    exact mul_le_of_le_one_right hd.shift_range.1.le (by linarith only [(short_range hd).2])

lemma mass {w : Weights} {k : ℝ} (hh : 0 < H) (hr : 0 < r)
    (hm : 21*w.mass*r ≤ k) : 21*R^2/H*w.mass ≤ k*R^2/(H*r) := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg R)]

private lemma small_term (hh : 0 < H) (h₁ : H ≤ 1/10^9) :
    (H^(3/2:ℝ))^2 ≤ (H*(1.4*H^(-(2/3:ℝ))))^4/100 := by
  rw [← Real.rpow_mul_natCast hh.le,mul_left_comm]
  have he : H * H^(-(2/3:ℝ)) = H^(1/3:ℝ) := by
    rw [show (1/3:ℝ) = 1+ -(2/3) by norm_num,Real.rpow_add hh,Real.rpow_one]
  rw [he,mul_pow,← Real.rpow_mul_natCast hh.le]
  push_cast
  have hu := Real.rpow_le_rpow_of_exponent_ge hh (by linarith only [h₁])
    (show (1:ℝ) ≤ 5/3 by norm_num)
  rw [Real.rpow_one] at hu
  have heq : (3/2:ℝ)*2 = 5/3+1/3*4 := by norm_num
  rw [heq, Real.rpow_add hh]
  exact (mul_le_mul_of_nonneg_right (show H^(5/3:ℝ) ≤ 1.4^4/100 by linarith only [h₁,hu])
    (by positivity)).trans (by apply le_of_eq; ring)

open Clock

lemma Law.first (hl : Law D n) (hd : Large d) (hn : d ≤ n) (hx : x ∈ Icc (0:ℝ) 5) (b : ℝ) :
    lpNorm (1-centre D b (longStep d) x / centre D b (longStep d*√2) x) 2 D.ν ≤
      Price.first d := by
  let H := longStep d
  let R := 2*H^(-(2/5:ℝ))
  have hh : 0 < H := hd.shift_range.1
  have hp : 0 < R := by unfold R; positivity
  have hr : Disk n H R := Disk.initial hd hn (by norm_num) (by norm_num)
  have hv := (steps hd hn).1.trans (steps hd hn).2
  have hm := hr.blocks (hd.mono hn) hv (by norm_num : (45:ℝ) ≤ 100)
  have hm' : 21*R^2/H*(Weights.first (√2)).mass ≤ 45*R^2/H :=
    (mul_le_mul_of_nonneg_left Weights.first_mass_sqrt (by positivity)).trans
      (by field_simp; norm_num)
  have ha := hl H R _ b x hh hd.shift_range.2 hr.large hr.small hm hx _
    (Weights.first_valid ⟨by positivity,two.2⟩) hm'
  have hb := price (j:=2) (p:=2/5) (q:=1) (c:=2) (k:=45) (M:=45*R^2/H) hh
    (by norm_num) (by norm_num) (by positivity) (R:=R) rfl (by rw [Real.rpow_one])
    (by norm_num) (Weights.first_drift (by norm_num : (√2)^2 ≤ 2) ⟨by positivity,hr.small⟩)
  simp only [Weights.combination,Weights.first,pow_one,pow_zero,mul_one] at ha
  refine (ha.trans hb).trans (le_trans ?_ (Price.first_bound hd))
  apply le_of_eq
  dsimp only [H]
  rw [log_step hd]
  norm_num

lemma Law.second (hl : Law D n) (hd : Large d) (hn : d ≤ n) (hx : x ∈ Icc (0:ℝ) 5) (b : ℝ) :
    lpNorm (1-centre D b (longStep d) x * centre D b (longStep d*√3) x /
      (centre D b (longStep d*√2) x)^2) 2 D.ν ≤ Price.second d := by
  let H := longStep d
  let R := 1.5*H^(-(4/7:ℝ))
  have hh : 0 < H := hd.shift_range.1
  have hp : 0 < R := by unfold R; positivity
  have hr : Disk n H R := Disk.initial hd hn (by norm_num) (by norm_num)
  have hv := (steps hd hn).1.trans (steps hd hn).2
  have hm := hr.blocks (hd.mono hn) hv (by norm_num : (100:ℝ) ≤ 100)
  have hm' : 21*R^2/H*Weights.second.mass ≤ 100*R^2/H :=
    (mul_le_mul_of_nonneg_left Weights.second_mass (by positivity)).trans
      (by field_simp; norm_num)
  have ha := hl H R _ b x hh hd.shift_range.2 hr.large hr.small hm hx _ Weights.second_valid hm'
  have hb := price (j:=4) (p:=4/7) (q:=1) (c:=1.5) (k:=100) (M:=100*R^2/H) hh
    (by norm_num) (by norm_num) (by positivity) (R:=R) rfl (by rw [Real.rpow_one])
    (by norm_num) (Weights.second_drift ⟨by positivity,hr.small⟩)
  simp only [Weights.combination,Weights.second,pow_one,mul_one] at ha
  have hdiv (A B C : Ω → ℂ) : A/B*(C/B) = A*C/B^2 := by
    funext y
    simp only [Pi.div_apply,Pi.mul_apply,div_mul_div_comm,pow_two]
  rw [hdiv] at ha
  refine (ha.trans hb).trans (le_trans ?_ (Price.second_bound hd))
  apply le_of_eq
  dsimp only [H]
  rw [log_step hd]
  norm_num


def fitted (D : Cut Ω) (b H x : ℝ) : Ω → ℂ :=
  (centre D b H x / centre D b (H*√2) x)^3 * centre D b (H*√3) x

lemma measurable_centre (hm : ∀ t, Measurable (D.p t)) (b H x : ℝ) :
    Measurable (centre D b H x) := by
  unfold centre phase
  fun_prop

lemma norm_centre (D : Cut Ω) (b H x : ℝ) (y : Ω) : ‖centre D b H x y‖ = 1 := by
  exact Complex.norm_exp_I_mul_ofReal _

lemma Law.short (hl : Law D n) (hme : ∀ t, Measurable (D.p t))
    (hd : Large d) (hn : d ≤ n) (hx : x ∈ Icc (0:ℝ) 5) (b : ℝ) :
    lpNorm (fitted D b (longStep d) x - centre D b ((longStep d)^(5/2:ℝ)) x) 2 D.ν ≤
      (longStep d)^(2/3:ℝ) *
      (1.275/1.4 * ((23/6)*(log d/27)+log 98+16) + 0.7*1.4^8) := by
  let H := longStep d
  let R := 1.4*H^(-(2/3:ℝ))
  let r := H^(3/2:ℝ)
  have hh : 0 < H := hd.shift_range.1
  have hp : 0 < R := by unfold R; positivity
  have hr : Disk n H R := Disk.initial hd hn (by norm_num) (by norm_num)
  have ht : r ∈ Ioc (0:ℝ) (1/10) := short_range hd
  have hm := hr.blocks (hd.mono hn) (steps hd hn).1 (by norm_num : (50:ℝ) ≤ 100)
  have hm' : 21*R^2/H*(Weights.third r).mass ≤ 50*R^2/H^(5/2:ℝ) := by
    rw [← short_eq hh]
    have hu := Weights.third_mass ht
    rw [le_div_iff₀ ht.1] at hu
    exact mass hh ht.1 (by linarith only [hu])
  have ha := hl H R _ b x hh hd.shift_range.2 hr.large hr.small hm hx _
    (Weights.third_valid ⟨ht.1,by linarith only [ht.2]⟩) hm'
  have hb := price (j:=6) (p:=2/3) (q:=5/2) (c:=1.4) (k:=50) (M:=50*R^2/H^(5/2:ℝ)) hh
    (by norm_num) (by norm_num) (by positivity) (R:=R) rfl le_rfl (by norm_num)
    (Weights.third_drift (small_term hh hd.shift_range.2) ⟨by positivity,hr.small⟩)
  have he : (Weights.third r).combination D b H x =
      fitted D b H x / centre D b (H^(5/2:ℝ)) x := by
    simp only [Weights.combination,Weights.third,pow_one,mul_one,r,short_eq hh,fitted,mul_div_assoc]
  have hfit : Measurable (fitted D b H x) :=
    by
      have hm₁ := (measurable_centre hme b H x).div (measurable_centre hme b (H*√2) x)
      rw [fitted,pow_succ,pow_two]
      exact ((hm₁.mul hm₁).mul hm₁).mul (measurable_centre hme _ _ _)
  rw [he,ratio _ hfit (measurable_centre hme _ _ _) (norm_centre _ _ _ _)] at ha
  refine (ha.trans hb).trans ?_
  apply le_of_eq
  dsimp only [H]
  rw [log_step hd]
  norm_num

end Kpz.Profile.UniformColour.Certificate.Angular
