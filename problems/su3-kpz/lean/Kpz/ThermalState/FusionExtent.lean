import Kpz.ThermalState.FusionFundamental

/-!
# Uniform estimates for complex rapidities
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def extent (n : ℕ) (z : ℂ) : ℝ := (n:ℝ) + 1 + |z.re|
def cone (n : ℕ) (z : ℂ) : Prop := 8 * |z.im| ≤ extent n z

lemma extent_pos (n : ℕ) (z : ℂ) : 0 < extent n z := by
  unfold extent;positivity

lemma extent_width (n : ℕ) (z : ℂ) : (n:ℝ)+1 ≤ extent n z :=
  le_add_of_nonneg_right (abs_nonneg _)

lemma room_extent {z : ℂ} (h : cone n z) : extent n z ≤ 4 * room n z := by
  have he (e : Bool) : extent n z / 4 ≤ ‖lineFactor e n z‖ := by
    have hr := Complex.abs_re_le_norm (lineFactor e n z)
    have hi := Complex.abs_im_le_norm (lineFactor e n z)
    unfold cone extent at *
    rw [show (lineFactor e n z).re = z.re by cases e <;> simp [lineFactor,tip,Complex.mul_re]] at hr
    cases e
    · have h₁ := (neg_le_abs _).trans hi
      rw [show (lineFactor false n z).im = z.im - 1/2*(n+1) by
        simp [lineFactor,tip,Complex.mul_im];ring] at h₁
      linarith [le_abs_self z.im]
    · have h₁ := (le_abs_self _).trans hi
      rw [show (lineFactor true n z).im = z.im + 1/2*(n+1) by
        simp [lineFactor,tip,Complex.mul_im]] at h₁
      linarith [neg_le_abs z.im]
  linarith [show extent n z / 4 ≤ room n z from le_min (he true) (he false)]

lemma cone_strip {z : ℂ} (hz : Jet.Strip.inside z) (hs : 4 ≤ extent n z) : cone n z := by
  unfold cone
  change |z.im| ≤ 1/2 at hz
  linarith

lemma Large.on_cone {P : ℕ → ℂ → Prop} (h : Large P) :
    ∃ L : ℝ, ∀ n z, cone n z → L ≤ extent n z → P n z := by
  obtain ⟨R,h⟩ := h
  exact ⟨4*R,fun n z hc he => h n z (by linarith [room_extent hc])⟩

lemma Fraction.uniform {f : ScalarField} {k : ℕ} (h : Fraction k f) :
    ∃ C L : ℝ, 0 ≤ C ∧ ∀ n z, cone n z → L ≤ extent n z →
      ‖f n z‖ * extent n z ^ k ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.bound
  obtain ⟨L,hl⟩ := hb.on_cone
  refine ⟨C*4^k,L,by positivity,fun n z hc he => ?_⟩
  have hx := (hl n z hc he).2
  calc
    _ ≤ ‖f n z‖ * (4 * room n z) ^ k := by
      have := extent_pos n z
      gcongr;exact room_extent hc
    _ = ‖f n z‖ * room n z ^ k * 4^k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)

end Kpz.ThermalState.Fusion
