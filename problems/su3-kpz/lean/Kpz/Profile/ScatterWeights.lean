import Kpz.Profile.ScatterGreenScale
import Kpz.Profile.ScatterCenteredDerivative

/-!
# From the Green functions to the signed Poisson intensities

The quantum weight subtracts the cutoff at the central width before
summing the two neighbours. In the continuum the same subtraction
leaves the two terms in the product rule involving derivatives of
the cutoff. Both expressions vanish away from the transition region.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Kpz.Profile.Scatter.Cell

variable (C : Cutoff) (d a : ℕ) (j : Fin 2) {M s ε r : ℝ}

def Cutoff.atScale (C : Cutoff) (M x : ℝ) := C.c (x / M)

lemma Cutoff.scale_smooth (M : ℝ) : ContDiff ℝ ∞ (C.atScale M) :=
  C.smooth.comp (contDiff_id.div_const M)

lemma Cutoff.scale_mul (hm : 0 < M) (x : ℝ) : C.atScale M (M * x) = C.c x := by
  rw [atScale, mul_div_cancel_left₀ _ hm.ne']

lemma Cutoff.scale_left (hm : 0 < M) (hs : s ≤ M) : C.atScale M s = 1 :=
  C.left _ ((div_le_one hm).mpr hs)

lemma Cutoff.scale_right (hm : 0 < M) (hs : 2 * M ≤ s) : C.atScale M s = 0 :=
  C.right _ ((le_div_iff₀ hm).mpr hs)

def widthWeight (M s u : ℝ) :=
  (C.atScale M (s - 1) - C.atScale M s) * widthGreen d a j (s - 1) u +
  (C.atScale M (s + 1) - C.atScale M s) * widthGreen d a j (s + 1) u

def continuumWeight (ε r v : ℝ) :=
  2 * deriv (C.atScale ε) r * deriv (fun t => continuumGreen d j t v) r +
  deriv (deriv (C.atScale ε)) r * continuumGreen d j r v

lemma widthWeight_zero (hm : 0 < M) (hs : s ∉ Icc (M - 1) (2 * M + 1)) (u : ℝ) :
    widthWeight C d a j M s u = 0 := by
  rw [widthWeight]
  by_cases h : s < M - 1
  · rw [C.scale_left hm (show s - 1 ≤ M by linarith), C.scale_left hm (show s ≤ M by linarith),
      C.scale_left hm (show s + 1 ≤ M by linarith)]
    ring
  have g : 2 * M + 1 < s := lt_of_not_ge fun h' => hs ⟨le_of_not_gt h, h'⟩
  rw [C.scale_right hm (show 2 * M ≤ s - 1 by linarith),
    C.scale_right hm (show 2 * M ≤ s by linarith),
    C.scale_right hm (show 2 * M ≤ s + 1 by linarith)]
  ring

lemma continuumWeight_zero (he : 0 < ε) (hr : r ∉ Icc ε (2 * ε)) (v : ℝ) :
    continuumWeight C d j ε r v = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, C.atScale ε =ᶠ[𝓝 r] fun _ => k := by
    by_cases h : r < ε
    · exact ⟨1, (gt_mem_nhds h).mono fun _ hx => C.scale_left he (le_of_lt hx)⟩
    have g : 2 * ε < r := lt_of_not_ge fun h' => hr ⟨le_of_not_gt h, h'⟩
    exact ⟨0, (lt_mem_nhds g).mono fun _ hx => C.scale_right he (le_of_lt hx)⟩
  rw [continuumWeight, hk.deriv_eq, hk.deriv.deriv_eq]
  simp

lemma widthWeight_scale (hm : 0 < M) (z u : ℝ) :
    widthWeight C d a j M (M * z) u =
      difference (weighted C d a j) z M⁻¹ (direction M u) / (M + |u|) ^ (4 + j.val) := by
  have hw (x : ℝ) :
      (C.atScale M (M * x) - C.atScale M (M * z)) * widthGreen d a j (M * x) u =
        M ^ 2 / (M + |u|) ^ (4 + j.val) * weighted C d a j (x, z, M⁻¹, direction M u) := by
    rw [widthGreen_scale hm d a j x z u, C.scale_mul hm, C.scale_mul hm, weighted]
    ring
  have h₀ : weighted C d a j (z, z, M⁻¹, direction M u) = 0 := by simp [weighted]
  rw [widthWeight, show M * z - 1 = M * (z - M⁻¹) by rw [mul_sub, mul_inv_cancel₀ hm.ne'],
    show M * z + 1 = M * (z + M⁻¹) by rw [mul_add, mul_inv_cancel₀ hm.ne'], hw, hw,
    difference, secondDifference, h₀, inv_pow, div_inv_eq_mul]
  ring

end Kpz.Profile.Scatter.Cell
