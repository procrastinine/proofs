module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp

/-!
# A scalar integral for spectral averaging

A dissipative resolvent has nonnegative imaginary part on the real axis.
To integrate it, subtract a scalar pole with the same leading coefficient
at infinity. The remainder has a vanishing integral along the three upper
sides of a growing rectangle. Only differentiability on the closed upper
half-plane and a uniform remainder at infinity are needed.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Complex
open scoped Interval

namespace Mbl.Sun

private theorem rectangle_bound {f : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hd : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → ‖f z‖ ≤ B) :
    ‖∫ x : ℝ in -R..R, f x‖ ≤ 4 * R * B := by
  have hc := integral_boundary_rect_eq_zero_of_differentiableOn f
      (⟨-R, 0⟩ : ℂ) (⟨R, R⟩ : ℂ) (by
        intro z hz
        have hz' : z.im ∈ uIcc (0 : ℝ) R := (mem_reProdIm.mp hz).2
        rw [uIcc_of_le hR.le] at hz'
        exact (hd z hz'.1).differentiableWithinAt)
  simp only [ofReal_zero, zero_mul, add_zero, smul_eq_mul] at hc
  have ht : ‖∫ x : ℝ in -R..R, f (x + R * I)‖ ≤ B * (2 * R) := by
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_)
    · rw [abs_of_pos (by linarith : 0 < R - -R)]
      exact le_of_eq (by ring)
    intro x _
    apply hb
    · simpa using hR.le
    · simpa using im_le_norm ((x : ℂ) + R * I)
  have hv (u : ℝ) (hu : |u| = R) :
      ‖I * ∫ y : ℝ in 0..R, f (u + y * I)‖ ≤ B * R := by
    rw [norm_mul, norm_I, one_mul]
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_)
    · simp [abs_of_pos hR]
    intro y hy
    rw [uIoc_of_le hR.le] at hy
    apply hb
    · simpa using hy.1.le
    · simpa [hu] using abs_re_le_norm ((u : ℂ) + y * I)
  have he : (∫ x : ℝ in -R..R, f x) =
      (∫ x : ℝ in -R..R, f (x + R * I)) -
      I * (∫ y : ℝ in 0..R, f (R + y * I)) +
      I * (∫ y : ℝ in 0..R, f (-R + y * I)) := by
    push_cast at hc
    linear_combination hc
  rw [he]
  apply le_trans (norm_add_le _ _)
  have hl := hv (-R) (by simp [abs_of_pos hR])
  rw [Complex.ofReal_neg] at hl
  apply le_trans (add_le_add (norm_sub_le _ _) hl)
  have hr := hv R (abs_of_pos hR)
  linarith

private theorem ref_pole {z : ℂ} (hz : 0 ≤ z.im) :
    ‖z‖ ≤ ‖z + I‖ ∧ z + I ≠ 0 := by
  constructor
  · have hs : ‖z‖ ^ 2 ≤ ‖z + I‖ ^ 2 := by
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, I_re, add_zero, add_im, I_im]
      nlinarith
    nlinarith [norm_nonneg z, norm_nonneg (z + I)]
  · intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith

private theorem remainder_bound {f : ℂ → ℂ} {c B R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (hb : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ * ‖z * f z + c‖ ≤ B)
    (z : ℂ) (hz : 0 ≤ z.im) (hr : R ≤ ‖z‖) :
    ‖f z + c / (z + I)‖ ≤ (B + c) / R^2 := by
  obtain ⟨hzl, hn⟩ := ref_pole hz
  have hz' : 0 < ‖z + I‖ := norm_pos_iff.mpr hn
  have he : z * (f z + c / (z + I)) =
      (z * f z + c) - c * I / (z + I) := by
    field_simp
    ring
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖f z + c / (z + I)‖ * ‖z‖ ^ 2 := by gcongr
    _ = ‖z‖ * ‖z * (f z + c / (z + I))‖ := by rw [norm_mul]; ring
    _ ≤ ‖z‖ * (‖z * f z + c‖ + ‖c * I / (z + I)‖) := by
      rw [he]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ B + c := by
      rw [mul_add]
      refine add_le_add (hb z hz) ?_
      rw [norm_div, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hc,
          ← mul_div_assoc, div_le_iff₀ hz', mul_comm c]
      exact mul_le_mul_of_nonneg_right hzl hc


private theorem ref_pole_im (c x : ℝ) :
    ((c : ℂ) / (x + I)).im = -(c * (1 + x ^ 2)⁻¹) := by
  rw [div_eq_mul_inv, mul_im, inv_im]
  simp only [ofReal_re, ofReal_im, normSq_apply, add_re, add_im, I_re, I_im]
  ring

/-- The mass bound for the imaginary part of a scalar analytic function in
the upper half-plane. The decay hypothesis says that the principal term of
the function at infinity is exactly $-c/z$. -/
theorem im_integral_le_pi {f : ℂ → ℂ} {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hd : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ f z)
    (hp : ∀ x : ℝ, 0 ≤ (f x).im)
    (hb : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ * ‖z * f z + c‖ ≤ B)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ x : ℝ in a..b, (f x).im) ≤ Real.pi * c := by
  let g : ℂ → ℂ := fun z => f z + c / (z + I)
  have hg (z : ℂ) (hz : 0 ≤ z.im) : DifferentiableAt ℂ g z :=
    (hd z hz).add (differentiableAt_const _ |>.div
      (differentiableAt_id.add (differentiableAt_const _)) (ref_pole hz).2)
  have hfc : Continuous (fun x : ℝ => (f x).im) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact continuous_im.continuousAt.comp
      ((hd x (by simp)).continuousAt.comp continuous_ofReal.continuousAt)
  have hgc : Continuous (fun x : ℝ => g x) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (hg x (by simp)).continuousAt.comp continuous_ofReal.continuousAt
  apply le_of_forall_pos_le_add
  intro ε hε
  let R := 1 + |a| + |b| + 4 * (B + c) / ε
  have hR : 0 < R := by unfold R; positivity
  have hRa : -R ≤ a := by
    unfold R
    linarith [neg_le_abs a, abs_nonneg b, show 0 ≤ 4 * (B + c) / ε by positivity]
  have hRb : b ≤ R := by
    unfold R
    linarith [le_abs_self b, abs_nonneg a, show 0 ≤ 4 * (B + c) / ε by positivity]
  have hRε : 4 * R * ((B + c) / R ^ 2) ≤ ε := by
    have hx : 4 * (B + c) / ε ≤ R := by unfold R; linarith [abs_nonneg a, abs_nonneg b]
    rw [div_le_iff₀ hε] at hx
    field_simp
    linarith
  have hr := (rectangle_bound hR hg (remainder_bound hc hR hb)).trans hRε
  have hm : (∫ x : ℝ in -R..R, (g x).im) ≤ ε := by
    have he : (∫ x : ℝ in -R..R, (g x).im) =
        (∫ x : ℝ in -R..R, g x).im :=
      Complex.imCLM.intervalIntegral_comp_comm (hgc.intervalIntegrable _ _)
    rw [he]
    exact (im_le_norm _).trans hr
  have hgi (x : ℝ) : (g x).im = (f x).im - c * (1 + x ^ 2)⁻¹ := by
    dsimp [g]
    rw [ref_pole_im]
    exact (sub_eq_add_neg _ _).symm
  simp_rw [hgi] at hm
  have hrc : Continuous (fun x : ℝ => c * (1 + x ^ 2)⁻¹) :=
    continuous_const.mul ((continuous_const.add (continuous_id'.pow 2)).inv₀
      fun x => by change 1 + x ^ 2 ≠ (0 : ℝ); positivity)
  rw [intervalIntegral.integral_sub (hfc.intervalIntegrable _ _)
    (hrc.intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_inv_one_add_sq] at hm
  apply le_trans (intervalIntegral.integral_mono_interval hRa hab hRb
    (Filter.Eventually.of_forall hp) (hfc.intervalIntegrable _ _))
  have ha : Real.arctan R - Real.arctan (-R) ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two R, Real.neg_pi_div_two_lt_arctan (-R)]
  linarith [mul_le_mul_of_nonneg_left ha hc]

end Mbl.Sun

