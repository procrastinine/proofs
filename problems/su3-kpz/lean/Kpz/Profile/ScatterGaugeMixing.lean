import Kpz.Profile.ScatterGaugeMarks

/-!
# Signed averages on separated scales

The number of labels in a single scale can be arbitrarily large.
Its contribution is estimated by total variation and the ratio of
the spectral denominator to the row variance. For distinct scales,
the estimate uses the actual Gram matrix.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.LaxFamily
open Kpz.Fibre Kpz.Setting
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical Innovation

variable {α β E : Type} [Fintype α] [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def linear (c : α → ℝ) (X : α → β → E) (j : β) :=
  ∑ k, (c k:ℂ) • X k j

lemma linear_covariance {c e : α → ℝ} {X Y : α → β → E} {B : ℝ}
    (h : ∀ i j, |covariance (X i) (Y j)| ≤ B) :
    |covariance (linear c X) (linear e Y)| ≤ (∑ i, |c i|)*(∑ j, |e j|)*B := by
  unfold linear
  rw [covariance_sum,Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have he : covariance (fun l => (c i:ℂ) • X i l) (fun l => (e j:ℂ) • Y j l) =
      c i * e j * covariance (X i) (Y j) := by
    simp only [covariance,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      Complex.re_ofReal_mul,← Finset.mul_sum,mul_assoc]
    rw [mul_left_comm]
  rw [he,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (by positivity)

variable {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {D B ρ : ℝ}

/-- A finite signed family, grouped by increasing spectral radius. -/
structure Scales (x : Fin m → α → Mark d) (c : Fin m → α → ℝ) (D B ρ : ℝ) : Prop where
  size : 0 ≤ D
  mass : 0 ≤ B
  ratio : 0 < ρ
  small : 6*ρ ≤ 1
  bounded : ∀ i j, 2*markDenom (x i j) ≤ D*markVariance (x i j)
  variation : ∀ i, ∑ j, |c i j| ≤ B
  apart : ∀ i k, i < k → ∀ j l, markRadius (x i j) ≤ ρ * markRadius (x k l)

namespace Scales

variable {x : Fin m → α → Mark d} {c : Fin m → α → ℝ} (h : Scales x c D B ρ)

def piece (x : Fin m → α → Mark d) (c : Fin m → α → ℝ) (i : Fin m) :=
  linear (c i) (fun j => colourVector hS (x i j))

include h

lemma individual (i : Fin m) (j : α) :
    covariance (colourVector hS (x i j)) (colourVector hS (x i j)) ≤ D*(n*S.V.cT) := by
  rw [colour_variance,mul_comm D]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) S.cV_pos.le)
  have hγ := mark_variance_pos S.two_le (x i j)
  have hp := (div_le_iff₀ hγ).mpr (h.bounded i j)
  rw [sub_div]
  linarith [show 0 < 1/markVariance (x i j) by positivity]

lemma diagonal (i : Fin m) :
    covariance (piece hS x c i) (piece hS x c i) ≤ B^2 * (D*(n*S.V.cT)) := by
  apply (le_abs_self _).trans
  have hb := h.mass
  have hd := h.size
  have hv := S.cV_pos
  refine (linear_covariance (B := D*(n*S.V.cT)) ?_).trans ?_
  · intro j l
    refine (covariance_bound _ _).trans ?_
    linarith [h.individual hS i j,h.individual hS i l]
  rw [sq]
  gcongr <;> exact h.variation _

lemma ordered (i k : Fin m) (hik : i < k) :
    |covariance (piece hS x c i) (piece hS x c k)| ≤ B^2 * (6*ρ*(n*S.V.cT)) := by
  have hb := h.mass
  have hr := h.ratio
  have hv := S.cV_pos
  refine (linear_covariance (B := 6*ρ*(n*S.V.cT)) ?_).trans ?_
  · intro j l
    have hz := h.apart i k hik j l
    have hp := zero_lt_one.trans_le (mark_radius_ge (x k l))
    have hs : 6 * markRadius (x i j) ≤ markRadius (x k l) := by
      linarith [mul_le_mul_of_nonneg_right h.small hp.le]
    refine (colour_covariance hS hs).trans ?_
    gcongr
    exact (div_le_iff₀ hp).mpr hz
  rw [sq]
  gcongr <;> exact h.variation _

lemma different (i k : Fin m) (hik : i ≠ k) :
    |covariance (piece hS x c i) (piece hS x c k)| ≤ B^2 * (6*ρ*(n*S.V.cT)) := by
  rcases lt_or_gt_of_ne hik with hi|hi
  · exact h.ordered hS i k hi
  rw [covariance_symm]
  exact h.ordered hS k i hi

theorem total (j : Fin n) :
    ‖∑ i, piece hS x c i j‖^2 ≤ m * B^2 * (D + 6*m*ρ) * (n*S.V.cT) := by
  have hr := h.ratio
  have hv := S.cV_pos
  refine (sum_variance_at _ (by positivity) (h.diagonal hS) (h.different hS) j).trans_eq ?_
  rw [Fintype.card_fin]
  ring

end Scales
end Kpz.Profile.Cut.Contact
