import Kpz.Profile.ScatterGreen

/-!
# The remainder after shifting a Green weight

A Green weight is a constant times two inverse quadratic factors.
Each denominator has a small relative change for shifts of at most
one twentieth of the width. Expanding the two reciprocal factors
by exact division bounds the second-order remainder by a multiple
of the unshifted weight.
-/

noncomputable section

open Real
namespace Kpz.Headline.Static.Comparison.Green
open Kpz.Profile.Scatter.Cell

variable {s u δ A B z t : ℝ}

/-- Lower envelope for the quadratic denominators at a given width. -/
def lower (s u : ℝ) := (0.49*s)^2+u^2

lemma lower_pos (hs : 0 < s) (u : ℝ) : 0 < lower s u := by
  unfold lower
  positivity

lemma lower_le {b : ℝ} (hs : 0 < s) (hb : 0.98*s ≤ b) (u : ℝ) :
    lower s u ≤ denominator b u := by
  unfold lower denominator
  linarith only [pow_le_pow_left₀ (by positivity) hb 2]

lemma lower_weight (s u : ℝ) :
    (s+|u|)^2 ≤ 5.25 * lower s u := by
  unfold lower
  nlinarith only [sq_nonneg (s-4.25*|u|),sq_abs u,sq_nonneg s,sq_nonneg u,
    sq_nonneg (0.49*s-|u|)]

lemma lower_square (s u : ℝ) :
    s^2 ≤ 4.2 * lower s u := by
  unfold lower
  linarith [sq_nonneg s,sq_nonneg u]

lemma lower_linear (s u : ℝ) :
    2*|u| * s ≤ 2.05 * lower s u := by
  unfold lower
  linarith only [sq_nonneg (0.49*s-|u|),sq_abs u,sq_nonneg u,sq_nonneg s]

private lemma reciprocal (_ht : 0 ≤ t) (hu : t ≤ 1/20)
    {p : ℝ} (hp : |p| ≤ 2.3*t) :
    0 < 1-p ∧ |(1-p)⁻¹| ≤ 1.14 := by
  have hh := le_trans (le_abs_self _) hp
  have h : 0 < 1-p := by linarith
  refine ⟨h,?_⟩
  rw [abs_of_pos (inv_pos.mpr h),inv_le_iff_one_le_mul₀ h]
  linarith

private lemma reciprocal_pair (ht : 0 ≤ t) (hu : t ≤ 1/20)
    {p q : ℝ} (hp : |p| ≤ 2.3*t) (hq : |q| ≤ 2.3*t) :
    |(1-p)⁻¹*(1-q)⁻¹-1-(p+q)| ≤ 19*t^2 := by
  obtain ⟨hp',hp''⟩ := reciprocal ht hu hp
  obtain ⟨hq',hq''⟩ := reciprocal ht hu hq
  have H : (1-p)⁻¹*(1-q)⁻¹-1-(p+q) =
      p^2*(1-p)⁻¹ + q^2*(1-q)⁻¹ + p*q*(1-p)⁻¹*(1-q)⁻¹ := by
    field_simp
    ring
  rw [H]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  simp only [abs_mul,abs_pow]
  calc
    _ ≤ (2.3*t)^2*1.14 + (2.3*t)^2*1.14 +
        2.3*t*(2.3*t)*1.14*1.14 := by gcongr
    _ ≤ _ := by linarith only [sq_nonneg t]

private lemma variation (hs : 0 < s) (hδ : 0 ≤ δ) (hδ' : δ ≤ s/20)
    (ha : lower s u ≤ A) :
    |(2*u*δ-δ^2)/A| ≤ 2.3*(δ/s) := by
  have H := (lower_pos hs u).trans_le ha
  rw [abs_div,abs_of_pos H,div_le_iff₀ H]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg hδ,abs_of_nonneg (sq_nonneg δ)]
  have ht := (lower_linear s u).trans (mul_le_mul_of_nonneg_left ha (by norm_num))
  have hu := (lower_square s u).trans (mul_le_mul_of_nonneg_left ha (by norm_num))
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right ht hδ,
    mul_le_mul_of_nonneg_right hδ' (by positivity : 0 ≤ s*δ),
    mul_le_mul_of_nonneg_right hu hδ,mul_nonneg hδ H.le]

lemma slope (hs : 0 < s) (ha : lower s u ≤ A) (hb : lower s u ≤ B) :
    |2*u*(A⁻¹+B⁻¹)| * s ≤ 4.1 := by
  have h₁ (a : ℝ) (h : lower s u ≤ a) : 2*|u| * a⁻¹*s ≤ 2.05 := by
    have hh := (lower_pos hs u).trans_le h
    field_simp
    linarith only [lower_linear s u,h]
  have := (lower_pos hs u).trans_le ha
  have := (lower_pos hs u).trans_le hb
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (by positivity : 0 ≤ A⁻¹+B⁻¹)]
  linarith only [h₁ A ha,h₁ B hb]

private lemma reciprocal_step (hs : 0 < s) (hδ : 0 ≤ δ) (hδ' : δ ≤ s/20)
    (ha : lower s u ≤ A) (hb : lower s u ≤ B) :
    |(1-(2*u*δ-δ^2)/A)⁻¹*(1-(2*u*δ-δ^2)/B)⁻¹-1-
      δ*(2*u*(A⁻¹+B⁻¹))| ≤ 28*(δ/s)^2 := by
  have hu : δ/s ≤ 1/20 := (div_le_iff₀ hs).mpr (by linarith)
  have hh := reciprocal_pair (by positivity) hu
    (variation hs hδ hδ' ha) (variation hs hδ hδ' hb)
  have h₁ (a : ℝ) (h : lower s u ≤ a) : δ^2*a⁻¹ ≤ 4.2*(δ/s)^2 := by
    have hh := (lower_pos hs u).trans_le h
    have h' := (lower_square s u).trans (mul_le_mul_of_nonneg_left h (by norm_num))
    rw [div_pow]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg δ)]
  have h₂ := (lower_pos hs u).trans_le ha
  have h₃ := (lower_pos hs u).trans_le hb
  rw [abs_le] at hh ⊢
  simp only [div_eq_mul_inv] at hh h₁ ⊢
  constructor <;> linarith only [hh,h₁ A ha,h₁ B hb,
    show 0 ≤ δ^2*A⁻¹ by positivity,show 0 ≤ δ^2*B⁻¹ by positivity,
    sq_nonneg (δ*s⁻¹)]


theorem rational_step {b c : ℝ}
    (hs : 0 < s) (hδ : 0 ≤ δ) (hδ' : δ ≤ s/20)
    (hb : 0.98*s ≤ b) (hc : 0.98*s ≤ c) (hz : 0 ≤ z) (u : ℝ) :
    |rational 0 z (u-δ) (denominator b (u-δ)) (denominator c (u-δ))-
      rational 0 z u (denominator b u) (denominator c u)-
      δ*rational 1 z u (denominator b u) (denominator c u)| ≤
      28*(δ/s)^2*rational 0 z u (denominator b u) (denominator c u) := by
  have aux (x : ℝ) (hx : 0.98*s ≤ x) :
      denominator x (u-δ) = denominator x u * (1-(2*u*δ-δ^2)/denominator x u) := by
    have ht := denominator_pos (by linarith : 0 < x) u
    rw [mul_sub,mul_one,mul_div_cancel₀ _ ht.ne']
    unfold denominator
    ring
  have ha := lower_le hs hb u
  have he := lower_le hs hc u
  have h₁ := (lower_pos hs u).trans_le ha
  have h₂ := (lower_pos hs u).trans_le he
  have h := mul_le_mul_of_nonneg_right (reciprocal_step hs hδ hδ' ha he)
    (by positivity : 0 ≤ z/(denominator b u * denominator c u))
  simp only [rational,ite_true,mul_one,ite_eq_right (show (1:Fin 2) ≠ 0 by decide)]
  rw [aux b hb,aux c hc]
  convert h using 1
  rw [show ∀ y : ℝ, |y| * (z/(denominator b u * denominator c u)) =
      |y*(z/(denominator b u * denominator c u))| by
      intro y; rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ z/(denominator b u * denominator c u))]]
  congr 1
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Kpz.Headline.Static.Comparison.Green
