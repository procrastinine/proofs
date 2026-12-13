module

public import Kpz.Profile.WaveUniformContinuation
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# An off-circle neighbourhood for the covariance derivative

Near a negative real point the two complex arguments can be continued
on disks of radius comparable with the inverse cube root of the side
length. The second derivative of the scalar kernel is controlled by
Cauchy's formula on a smaller disk.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

variable {r a d M : ℝ}

def spectral (r : ℝ) (z : ℂ) := -Complex.exp (Complex.I * r * z)

private lemma log_aperture {z : ℂ} (hr : 0 < r) (hr' : r ≤ 1)
    (hz : ‖z‖ ≤ r/320) : ‖Complex.log (1+z)‖ ≤ r/310 := by
  have hz' : ‖z‖ < 1/2 := by linarith only [hz,hr']
  have hh : (1-‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith only [hz'])]
    linarith only [hz']
  apply (Complex.norm_log_one_add_le (by linarith only [hz'] : ‖z‖ < 1)).trans
  have hs := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 2) hh
    (inv_nonneg.mpr (by linarith only [hz'])) (sq_nonneg _)
  linarith only [hs,hz,hr,mul_le_mul_of_nonneg_right hr' hr.le]

/-- The logarithmic coordinates of a small physical disk are reachable
by the same real-diameter argument in both coordinates. -/
lemma reachable_ball (hr : 0 < r) (hr' : r ≤ 1) (ha : 1 ≤ a)
    (hal : log a ≤ 1261/10000 * r)
    {b : ℂ} (hb : b ∈ closedBall (-(a:ℂ)) (r/320)) :
    ∃ z : ℂ, reachable z ∧ spectral r z = b := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  let q := (b+a) / (-(a:ℂ))
  have hq : ‖q‖ ≤ r/320 := by
    rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add] at hb
    unfold q
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact (div_le_self (norm_nonneg _) ha).trans hb
  have hn : 1+q ≠ 0 := by
    intro he
    have hx : q = -1 := by linear_combination he
    rw [hx,norm_neg,norm_one] at hq
    linarith only [hq,hr']
  let w := Complex.log (1+q)
  let z := -Complex.I * ((log a:ℂ)+w) / (r:ℂ)
  have hw : ‖w‖ ≤ r/310 := log_aperture hr hr' hq
  refine ⟨z,?_,?_⟩
  · have hre : z.re = w.im/r := by
      unfold z
      rw [Complex.div_ofReal_re]
      simp
    have him : z.im = -(log a+w.re)/r := by
      unfold z
      rw [Complex.div_ofReal_im]
      simp
    have hl : |z.re| ≤ 1/310 := by
      rw [hre,abs_div,abs_of_pos hr,div_le_iff₀ hr]
      linarith only [(Complex.abs_im_le_norm w).trans hw]
    have hh : |z.im| ≤ 1261/10000 + 1/310 := by
      rw [him,abs_div,abs_neg,abs_of_pos hr,div_le_iff₀ hr]
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg (Real.log_nonneg ha)]
      linarith only [hal,(Complex.abs_re_le_norm w).trans hw]
    unfold reachable depth
    linarith only [hl,hh]
  · have hr₀ : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have ha₀ : (a:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have he : Complex.I * r * z = (log a:ℂ)+w := by
      unfold z
      rw [mul_div_assoc',← mul_assoc,show Complex.I*(r:ℂ)*(-Complex.I) = r by
        rw [mul_neg, mul_right_comm, Complex.I_mul_I]; ring]
      field_simp
    rw [spectral, he, Complex.exp_add,← Complex.ofReal_exp,Real.exp_log hp,
      show Complex.exp w = 1+q from Complex.exp_log hn]
    unfold q
    field_simp
    ring

def coordinates (r : ℝ) (F : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  fun z => F (spectral r z.1, spectral r z.2)

theorem covariance_derivative {F : ℂ × ℂ → ℂ} (hr : 0 < r) (hr' : r ≤ 1) (ha : 1 ≤ a)
    (hal : log a ≤ 1261/10000 * r) (hM : 0 ≤ M) (hd : 1 ≤ d)
    (hf : DifferentiableOn ℂ (coordinates r F) (closedBall 0 1))
    (hg : DifferentiableOn ℂ (fun b => F (-(a:ℂ),b)) (closedBall (-(a:ℂ)) (r/320)))
    (hc : ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖coordinates r F (u,v)‖ ≤ M)
    (ht : ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → u.im = 0 → v.im = 0 →
      ‖coordinates r F (u,v)‖ ≤ M * d^(-(199/100:ℝ))) :
    ‖iteratedDeriv 2 (fun b => F (-(a:ℂ),b)) (-(a:ℂ))‖ ≤
      2 * (M * d^(-(597/400:ℝ))) / (r/320)^2 := by
  have h₀ : 0 < r/320 := by positivity
  obtain ⟨u,hu,hu'⟩ := reachable_ball hr hr' ha hal
    (mem_closedBall_self h₀.le : -(a:ℂ) ∈ _)
  have he (b : ℂ) (hb : b ∈ sphere (-(a:ℂ)) (r/320)) :
      ‖F (-(a:ℂ),b)‖ ≤ M * d^(-(597/400:ℝ)) := by
    obtain ⟨v,hv,hv'⟩ := reachable_ball hr hr' ha hal (sphere_subset_closedBall hb)
    have hh := simultaneous_continuation hM hd hf hc ht hu hv
    simpa only [coordinates,hu',hv'] using hh
  simpa only [show Nat.factorial 2 = 2 by decide,Nat.cast_ofNat] using
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 h₀
      (hg.diffContOnCl_ball (subset_refl _)) he

end Kpz.Profile.UniformColour.Certificate
