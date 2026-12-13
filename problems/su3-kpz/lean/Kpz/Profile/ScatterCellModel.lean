import Kpz.Profile.ScatterGreen

/-!
# Smoothness of the normalized Green weights

At large rapidity we divide each quadratic denominator by the square
of M+|u|. This retains four inverse powers in the momentum weight and
five in the frequency weight. The remaining denominators are positive
on the full compact parameter set, including its infinite rapidity
boundary.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Kpz.Profile.Scatter.Cell

def scaledDen (b : ℝ) (p : Point) :=
  p.2.2.2.1 ^ 2 + (p.2.2.2.2 * (p.1 + b * p.2.2.1)) ^ 2 / 4

def model (d a : ℕ) (j : Fin 2) (p : Point) :=
  rational j (p.1 * (p.1 + d * p.2.2.1) / (2 * π * d)) p.2.2.2.1
    (scaledDen (a - (1 : ℝ)) p) (scaledDen (a + (1 : ℝ)) p)

def weighted (C : Cutoff) (d a : ℕ) (j : Fin 2) (p : Point) :=
  (C.c p.1 - C.c p.2.1) * model d a j p

variable {d a : ℕ} {p : Point} {b : ℝ}

lemma scaledDen_pos (hb : 0 ≤ b) (hp : p ∈ region directions) : 0 < scaledDen b p := by
  have hx : 0 < p.1 := lt_of_lt_of_le (by norm_num) hp.1.1
  have ht : 0 ≤ p.2.2.1 := hp.2.2.1.1
  have hθ : p.2.2.2 ∈ directions := hp.2.2.2
  have hs : 0 ≤ p.2.2.2.2 := hθ.1.2.1
  unfold scaledDen
  rcases hs.eq_or_lt with e | h
  · have he : |p.2.2.2.1| + p.2.2.2.2 = 1 := hθ.2
    have hw : p.2.2.2.1 ≠ 0 := by
      intro g
      rw [g, abs_zero, ← e] at he
      norm_num at he
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hw) (by positivity)
  positivity

lemma scaledDen_smooth (b : ℝ) : ContDiffAt ℝ ∞ (scaledDen b) p := by
  unfold scaledDen
  fun_prop

lemma model_smooth (hd : 1 ≤ d) (ha : 1 ≤ a) (j : Fin 2) (hp : p ∈ region directions) :
    ContDiffAt ℝ ∞ (model d a j) p := by
  have h₁ := scaledDen_pos (show 0 ≤ a - (1 : ℝ) by
    exact sub_nonneg.mpr (by exact_mod_cast ha)) hp
  have h₂ := scaledDen_pos (show 0 ≤ a + (1 : ℝ) by positivity) hp
  have h₃ : 0 < 2 * π * d := by positivity
  have h₄ : ContDiffAt ℝ ∞ (fun z : Point => z.1 * (z.1 + d * z.2.2.1) / (2 * π * d)) p := by
    fun_prop (disch := positivity)
  have h₅ := h₄.div ((scaledDen_smooth (a - (1 : ℝ))).mul
    (scaledDen_smooth (a + (1 : ℝ)))) (mul_pos h₁ h₂).ne'
  unfold model rational
  refine h₅.mul ?_
  split_ifs
  · exact contDiffAt_const
  exact (show ContDiffAt ℝ ∞ (fun z : Point => 2 * z.2.2.2.1) p by fun_prop).mul
    (((scaledDen_smooth _).inv h₁.ne').add ((scaledDen_smooth _).inv h₂.ne'))

lemma weighted_smooth (C : Cutoff) (hd : 1 ≤ d) (ha : 1 ≤ a) (j : Fin 2)
    (hp : p ∈ region directions) : ContDiffAt ℝ ∞ (weighted C d a j) p := by
  have h₁ : ContDiffAt ℝ ∞ (fun x : Point => C.c x.1) p := C.smooth.contDiffAt.comp p (by fun_prop)
  have h₂ : ContDiffAt ℝ ∞ (fun x : Point => C.c x.2.1) p := C.smooth.contDiffAt.comp p (by fun_prop)
  exact (h₁.sub h₂).mul (model_smooth hd ha j hp)

theorem cell_bounds (C : Cutoff) (hd : 1 ≤ d) (ha : 1 ≤ a) (j : Fin 2) :
    ∃ B, Bounds (weighted C d a j) B :=
  exists_bounds fun _ hp => weighted_smooth C hd ha j hp

end Kpz.Profile.Scatter.Cell
