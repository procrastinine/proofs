module

public import Kpz.Profile.WaveUniformAperture
public import Kpz.Profile.WaveUniformTorus

/-!
# Finite-length comparison of the covariance

The rectangle is rescaled to a square. After this rescaling the
second derivative of the kernel determines the physical observable
up to a normalization of order `d⁻²`. The radius in Cauchy's formula
is comparable to the spatial step, so this step cancels after taking
two derivatives.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

variable {d L x r a h M N : ℝ}

def aspect (L x : ℝ) := 1 + x * L^(-(1/3:ℝ))

def calibration (L x : ℝ) := (aspect L x)^(1/4:ℝ)

def side (L x : ℝ) := L * √(aspect L x)

def aperture (L x : ℝ) := 10 * L^(-(1/3:ℝ)) / (aspect L x)^(1/6:ℝ)

lemma aspect_bounds (hL : 10^170 ≤ L) (hx : x ∈ Icc (0:ℝ) 5) :
    0 < L^(-(1/3:ℝ)) ∧ L^(-(1/3:ℝ)) ≤ 1/100 ∧
      1 ≤ aspect L x ∧ aspect L x ≤ 21/20 := by
  have hp : 0 < L := by linarith only [hL]
  have h : 0 < L^(-(1/3:ℝ)) := by positivity
  have he : L^(-(1/3:ℝ)) ≤ 1/100 := by
    rw [Real.rpow_neg hp.le,one_div (100:ℝ)]
    refine inv_anti₀ (by norm_num) ?_
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast hp.le,
      show (1/3:ℝ)*(↑(3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
    linarith only [hL]
  refine ⟨h,he,le_add_of_nonneg_right (mul_nonneg hx.1 h.le),?_⟩
  unfold aspect
  linarith only [mul_le_mul hx.2 he h.le (by norm_num : (0:ℝ) ≤ 5)]

theorem calibration_bounds (hL : 10^170 ≤ L) (hx : x ∈ Icc (0:ℝ) 5) :
    0 < aperture L x ∧ aperture L x ≤ 1 ∧ 1 ≤ calibration L x ∧
    calibration L x ≤ 2 ∧ log (calibration L x) ≤ 1261/10000 * aperture L x ∧
    L^(-(1/3:ℝ)) ≤ aperture L x := by
  obtain ⟨hh,hh',hA,hA'⟩ := aspect_bounds hL hx
  have hp := zero_lt_one.trans_le hA
  have hk : 1 ≤ aspect L x ^ (1/6:ℝ) := Real.one_le_rpow hA (by norm_num)
  have hk' : aspect L x ^ (1/6:ℝ) ≤ 1261/1250 := by
    apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by norm_num)
    rw [← Real.rpow_mul_natCast hp.le,
      show (1/6:ℝ)*(↑(6:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
    linarith only [hA']
  have h₀ : 0 < aperture L x := by unfold aperture; positivity
  have hr : 12500/1261 * L^(-(1/3:ℝ)) ≤ aperture L x := by
    unfold aperture
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hk' hh.le]
  refine ⟨h₀,?_,Real.one_le_rpow hA (by norm_num),?_,?_,by linarith only [hr,hh]⟩
  · unfold aperture
    rw [div_le_one (by positivity)]
    linarith only [hh',hk]
  · refine le_trans (Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (1/4:ℝ) ≤ 1)) ?_
    rw [Real.rpow_one]
    linarith only [hA']
  · rw [calibration, Real.log_rpow hp]
    have hl := Real.log_le_sub_one_of_pos hp
    rw [aspect] at hl
    rw [aspect]
    linarith only [hl,hr,mul_le_mul_of_nonneg_right hx.2 hh.le]

private lemma scaled_derivative {w : ℂ} (hd : 1 ≤ d)
    (hh : 0 ≤ h) (hr : h ≤ r) (hr' : 0 < r) (ha : 0 ≤ a) (ha' : a ≤ 2) (hM : 0 ≤ M)
    (hw : ‖w‖ ≤ 2 * (M * d^(-(597/400:ℝ))) / (r/320)^2) :
    |-(h^2*a^2*w.re)| ≤ 10^6*M*d^(-(37/25:ℝ)) := by
  have hd₀ := zero_lt_one.trans_le hd
  rw [abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ h^2*a^2)]
  refine le_trans (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hh hr 2)
    (pow_le_pow_left₀ ha ha' 2) (by positivity) (by positivity))
    ((Complex.abs_re_le_norm w).trans hw) (abs_nonneg _) (by positivity)) ?_
  rw [show r^2*(2:ℝ)^2*(2*(M*d^(-(597/400:ℝ)))/(r/320)^2) =
    819200*M*d^(-(597/400:ℝ)) by field_simp; ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hM)
    (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) (by positivity) (by positivity)

private lemma normalized_bound {Q V : ℝ} (hd : 1 ≤ d) (hN : 10^3+1 ≤ N)
    (hQ : 0 ≤ Q) (hu : Q ≤ N) (he : |(1-(d^2)⁻¹)*Q - V| ≤
      10^6*N^36*d^(-(37/25:ℝ))) :
    |Q-V| ≤ N^38 * d^(-(37/25:ℝ)) := by
  have hn : 1 ≤ N := by linarith only [hN]
  have hd₀ := zero_lt_one.trans_le hd
  have hn₀ := zero_lt_one.trans_le hn
  have hs : (d^2)⁻¹ * Q ≤ N^36 * d^(-(37/25:ℝ)) := by
    rw [mul_comm,← Real.rpow_two,← Real.rpow_neg hd₀.le]
    have hk : N ≤ N^36 := by simpa using pow_le_pow_right₀ hn (by decide : (1:ℕ) ≤ 36)
    exact mul_le_mul (hu.trans hk) (Real.rpow_le_rpow_of_exponent_le hd (by norm_num))
        (by positivity) (by positivity)
  have he' : 10^6*N^36*d^(-(37/25:ℝ)) + N^36*d^(-(37/25:ℝ)) ≤
      N^38 * d^(-(37/25:ℝ)) := by
    rw [← add_mul,show N^38 = N^2*N^36 by ring]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_right (by nlinarith only [hN] : 10^6+1 ≤ N^2)
        (by positivity : 0 ≤ N^36)]) (by positivity)
  rw [abs_le] at he ⊢
  have hz : 0 ≤ (d^2)⁻¹ * Q := by positivity
  constructor <;> linarith only [he.1,he.2,hs,hz,he',show 0 ≤ N^36*d^(-(37/25:ℝ)) by positivity]

/-- Unscaled data for the difference of the two kernels on the square.
The physical observable at finite colour is `Q`; its counterpart at
infinite colour and the same finite observation length is `V`. -/
structure SquareKernel (F : ℂ × ℂ → ℂ) (d L x Q V : ℝ) : Prop where
  normalized : Q ≤ 5 * L^(1/3:ℝ)
  analytic : DifferentiableOn ℂ (coordinates (aperture L x) F) (closedBall 0 1)
  physical : DifferentiableOn ℂ (fun b => F (-(calibration L x:ℂ),b))
    (closedBall (-(calibration L x:ℂ)) (aperture L x/320))
  localBound : ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    ‖coordinates (aperture L x) F (u,v)‖ ≤ lengthBound L ^ 36
  annulus : DifferentiableOn ℂ F (Fourier.tube (lengthBound L))
  annulusBound : ∀ z ∈ Fourier.tube (lengthBound L), ‖F z‖ ≤ 2 * lengthBound L ^ 7
  flow : ∃ y, EnergyBound y (lengthBound L) d (side L x) ∧
    Fourier.meanSquare F ≤ y (side L x)^2
  read : (1-(d^2)⁻¹)*Q - V =
    -((L^(-(1/3:ℝ)))^2 * calibration L x ^ 2 *
      (iteratedDeriv 2 (fun b => F (-(calibration L x:ℂ),b)) (-(calibration L x:ℂ))).re)

lemma side_bounds (hL : 10^170 ≤ L) (hx : x ∈ Icc (0:ℝ) 5) :
    0 ≤ side L x ∧ side L x ≤ lengthBound L / 4 := by
  obtain ⟨_,_,_,hA⟩ := aspect_bounds hL hx
  have hl : 0 ≤ L := by linarith only [hL]
  have hb : √(aspect L x) ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num,by linarith only [hA]⟩
  refine ⟨mul_nonneg hl (Real.sqrt_nonneg _),?_⟩
  unfold side lengthBound
  linarith only [mul_le_mul_of_nonneg_left hb hl,hl]

theorem SquareKernel.circle_bound {F : ℂ × ℂ → ℂ} {Q V : ℝ}
    (h : SquareKernel F d L x Q V) (hL : 10^170 ≤ L)
    (hu : lengthBound L ^ 24 ≤ d) (hx : x ∈ Icc (0:ℝ) 5)
    {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖F (a,b)‖ ≤ lengthBound L ^ 36 * d^(-(199/100:ℝ)) := by
  have hN : 16 ≤ lengthBound L := by unfold lengthBound; linarith only [hL]
  have hd : 1 ≤ d := (one_le_pow₀ (by linarith only [hN] : 1 ≤ lengthBound L)).trans hu
  obtain ⟨y,hy,hm⟩ := h.flow
  obtain ⟨hs,h₁⟩ := side_bounds hL hx
  have ht : side L x ∈ Icc 0 (side L x) := ⟨hs,le_rfl⟩
  exact Fourier.uniform hd hN h.annulus h.annulusBound
    (hm.trans (pow_le_pow_left₀ (hy.positive _ ht) (hy.stable hN h₁ hu ht) 2)) ha hb

lemma spectral_norm {r : ℝ} {z : ℂ} (hz : z.im = 0) : ‖spectral r z‖ = 1 := by
  rw [spectral,norm_neg,Complex.norm_exp]
  simp [hz]

theorem SquareKernel.finite_length {F : ℂ × ℂ → ℂ} {Q V : ℝ}
    (h : SquareKernel F d L x Q V) (hL : 10^170 ≤ L)
    (hsize : lengthBound L ^ 24 ≤ d) (hx : x ∈ Icc (0:ℝ) 5) (hQ : 0 ≤ Q) :
    |Q-V| ≤ lengthBound L ^ 38 * d^(-(37/25:ℝ)) := by
  have hp : 1 ≤ L := by linarith only [hL]
  have hL₀ := zero_lt_one.trans_le hp
  have hN : 10^3+1 ≤ lengthBound L := by unfold lengthBound; linarith only [hp]
  have hd : 1 ≤ d := (one_le_pow₀ (by linarith only [hN] : 1 ≤ lengthBound L)).trans hsize
  have hu : Q ≤ lengthBound L := by
    have hh : L^(1/3:ℝ) ≤ L := (Real.rpow_le_rpow_of_exponent_le hp
      (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have hi := h.normalized
    unfold lengthBound
    linarith only [hh,hi,hp]
  refine normalized_bound hd hN hQ hu ?_
  rw [h.read]
  obtain ⟨hr,hr',ha,ha',hal,har⟩ := calibration_bounds hL hx
  have M : 0 ≤ lengthBound L ^ 36 := by positivity
  exact scaled_derivative hd (by positivity) har hr (zero_le_one.trans ha) ha' M
    (covariance_derivative hr hr' ha hal M hd h.analytic h.physical h.localBound
      (fun _ _ _ _ hz hw => h.circle_bound hL hsize hx (spectral_norm hz) (spectral_norm hw)))

end Kpz.Profile.UniformColour.Certificate
