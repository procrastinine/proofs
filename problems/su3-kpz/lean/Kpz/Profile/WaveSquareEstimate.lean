module

public import Kpz.Profile.WaveSquareDisks
public import Mathlib.Analysis.Complex.Liouville

/-!
# Finite rectangle comparison

The kernel on a square recovers a covariance on a rectangle by a second
derivative. The terms coming from this derivative and from the normalization
of the traceless matrices are estimated separately.
-/

@[expose] public section

noncomputable section

open Real Set Metric MeasureTheory
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate

namespace Square

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {s t d u x Q V : ℝ} {n : ℕ} {w : Window} {F : ℂ × ℂ → ℂ}

private lemma product (z v : ℂ) : ‖(z * conj v).re‖ ≤ (‖z‖^2 + ‖v‖^2) / 2 := by
  rw [Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, RCLike.norm_conj]
  nlinarith only [sq_nonneg (‖z‖-‖v‖)]

lemma covariance_bound (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : Clock.UnitCost D) (ht : 0 < t) (hv : 0 < s) :
    |Clock.covariance D t s| ≤ (t+s)/2 := by
  have h₁ := Clock.single hm hs hc 0 ht
  have h₂ := Clock.single hm hs hc 1 hv
  have he := Integrable.of_integral_ne_zero (h₁.trans_ne ht.ne')
  have hf := Integrable.of_integral_ne_zero (h₂.trans_ne hv.ne')
  rw [Clock.covariance, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((he.add hf).div_const 2) ?_).trans_eq ?_
  · exact ae_of_all _ (fun _ => product _ _)
  simp only [integral_div, Pi.add_apply, integral_add he hf, h₁, h₂]

lemma rectangle_bound (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : Clock.UnitCost D) (h : Geometry u x) :
    |Clock.rectangle D u x| ≤ 4 / u := by
  have hu := h.positive
  obtain ⟨ht,hv⟩ := h.lengths
  obtain ⟨he,hf⟩ := abs_le.mp (covariance_bound hm hs hc (ht.trans_le hv) ht)
  rw [Clock.rectangle,abs_mul,abs_of_nonneg (sq_nonneg u)]
  apply (mul_le_mul_of_nonneg_left
    (show |Clock.left u x + Clock.right u x - 2*Clock.covariance D
        (Clock.left u x) (Clock.right u x)| ≤ 2*(Clock.left u x + Clock.right u x) by
      rw [abs_le]; constructor <;> linarith only [he,hf]) (sq_nonneg u)).trans_eq
  rw [Clock.left,Clock.right]
  field_simp
  ring

/-- The two kernels are subtracted before estimating the derivative.
The term Q is the finite-colour measurement and V its infinite-colour
counterpart at the same lengths. -/
structure Kernel (F : ℂ × ℂ → ℂ) (L : ℝ) (n : ℕ) (u x Q V : ℝ) : Prop where
  analytic : DifferentiableOn ℂ F nonzero
  difference : Difference F n (side u x)
  dynamics : Dynamics F L n (side u x)
  read : (1-((n:ℝ)^2)⁻¹)*Q - V =
    -(u^2 * scale u x ^ 2 * (iteratedDeriv 2
      (fun b => F (-(scale u x:ℂ),b)) (-(scale u x:ℂ))).re)

lemma Kernel.cauchy (k : Kernel F (length d) n u x Q V) (hd : Large d) (hn : d ≤ n)
    (hw : w.available d x) (hu : longStep d ≤ u) (h : Geometry u x) :
    |(1-((n:ℝ)^2)⁻¹)*Q - V| ≤ 10^4 * envelope w (length d) := by
  have hu₀ := h.positive
  have hs := h.scale_bounds
  have ha := zero_lt_one.trans_le hs.1
  let L := length d
  have he := envelope_pos w L
  have hn' := (length_ninth hd.positive.le).trans_le hn
  obtain ⟨hdouble,hlocal⟩ := k.difference.growth h (length_lower hd) (h.side_bound hd hu)
    hn' k.analytic w
  have hr := k.dynamics.real_bound (length_lower hd) hn'
    h.side_positive.le (h.side_bound hd hu) (aperture_pos w h) (aperture_upper w h) hdouble
  have hcircle := circle_bound hd h hw
    (hdouble.analytic.mono (closedBall_subset_closedBall (by norm_num))) hlocal hr
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (show 0 < u/64 by positivity) ((physical_analytic h k.analytic).diffContOnCl_ball
      (subset_refl _)) hcircle
  simp only [show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat] at ht
  rw [k.read,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ u^2 * scale u x ^ 2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hs.2 2)
    (sq_nonneg u)) ((Complex.abs_re_le_norm _).trans ht) (abs_nonneg _) (by positivity)).trans ?_
  rw [show u^2*(1.01:ℝ)^2*(2*envelope w (length d)/(u/64)^2) =
      8356.6592 * envelope w (length d) by
    field_simp; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) he.le

theorem Kernel.estimate (k : Kernel F (length d) n u x Q V)
    (hd : Large d) (hn : d ≤ n) (hw : w.available d x)
    (hu : longStep d ≤ u) (h : Geometry u x) (hq : |Q| ≤ 4/u) :
    |Q-V| ≤ Price.lengthError d w.cost := by
  have hb := (k.cauchy hd hn hw hu h).trans (price hd hw)
  have hn' := (div_le_div_of_nonneg_right hq (sq_nonneg (n:ℝ))).trans (normalization w hd hn hu)
  rw [show Q-V = ((1-((n:ℝ)^2)⁻¹)*Q - V) + Q / (n:ℝ)^2 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  linarith only [hb,hn']

end Square

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)]

/-- The square kernels are evaluated at the side √(st) for each observation.
All thresholds are imposed on the lower colour count d, while the physical
kernel may use any count n at least d. -/
structure Square (D : ∀ m, Cut (S m)) (Z : ℝ → ℝ → ℝ) : Prop where
  kernel : ∀ {d n : ℕ} {x u : ℝ},
    Large d → d ≤ n → x ∈ Icc (0:ℝ) 5 →
    u ∈ Icc (longStep d) (longStep d * √3) →
    ∃ F, Square.Kernel F (length d) n u x (Clock.rectangle (D n) u x) (Z u x)

variable {D : ∀ m, Cut (S m)} {Z : ℝ → ℝ → ℝ} {d n : ℕ} {x e u : ℝ}

theorem Square.estimate (h : Square D Z) (hm : ∀ t, Measurable ((D n).p t))
    (hs : ScaleLaw (D n)) (hc : Clock.UnitCost (D n)) (hd : Large (d:ℝ)) (hn : d ≤ n)
    (hx : x ∈ Icc (0:ℝ) 5) (he : (e = 0.0001 ∧ x ≤ 1.8) ∨ (e = 0.02 ∧ Wide (d:ℝ)))
    (hu : u ∈ Icc (longStep d) (longStep d * √3)) :
    |Clock.rectangle (D n) u x - Z u x| ≤ Price.lengthError d e := by
  have hg := Square.geometry hd hx hu
  have hq := Square.rectangle_bound hm hs hc hg
  obtain ⟨w,hw,rfl⟩ : ∃ w : Square.Window, w.available d x ∧ e = w.cost := by
    rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨.near,h₂,h₁⟩
    exact ⟨.far,h₂,h₁⟩
  obtain ⟨F,k⟩ := h.kernel hd hn hx hu
  exact k.estimate hd (Nat.cast_le.mpr hn) hw hu.1 hg hq

end Kpz.Profile.UniformColour.Certificate
