import Kpz.Profile.ScatterMarkedLaw
import Kpz.Profile.ScatterGridIntegral

/-!
# Combining the signs in a quantum sample

The expectation of a test restricted to active marks can be computed
before rounding. Summing over the two signs then selects a single
orientation, up to the irrelevant choice at a zero of the density.
-/

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Scatter.Cell

variable {C : Cutoff} {d : ℕ} {ε N x t B L : ℝ} {f : RowIndex d × Bool → ℝ → ℝ}

def labelTest (N : ℝ) (f : RowIndex d × Bool → ℝ → ℝ) (y : Label d) :=
  f ((y.1.1, ⌊N * y.2.1⌋₊ - 1), y.1.2) (N * y.2.2)

lemma labelTest_measurable (N : ℝ) (hf : Measurable (Function.uncurry f)) :
    Measurable (labelTest N f) :=
  hf.comp (show Measurable (fun y : Label d =>
    (((y.1.1, ⌊N * y.2.1⌋₊ - 1), y.1.2), N * y.2.2)) by fun_prop)

def signedGrid (C : Cutoff) (d : ℕ) (ε N x t : ℝ) (f : RowIndex d × Bool → ℝ → ℝ)
    (a : Fin (d - 1)) (p : ℝ × ℝ) :=
  ∑ s : Bool, quantumRate C d ε N x t ((a, s), p) * labelTest N f ((a, s), p)

lemma signedGrid_eq (C : Cutoff) (ε N x t : ℝ) (f : RowIndex d × Bool → ℝ → ℝ)
    (a : Fin (d - 1)) (p : ℝ × ℝ) :
    signedGrid C d ε N x t f a p =
      |quantum C d (height a) ε N x t p.1 p.2| *
        f ((a, ⌊N * p.1⌋₊ - 1), decide (0 ≤ quantum C d (height a) ε N x t p.1 p.2)) (N * p.2) :=
  part_sum (fun s => f ((a, ⌊N * p.1⌋₊ - 1), s) (N * p.2)) _

namespace Window

variable (w : Window C d B ε N)

include w

lemma combine_signs (x t : ℝ) (hf : Measurable (Function.uncurry f))
    (hl : ∀ i u, |f i u| ≤ L) :
    (∫ y, quantumRate C d ε N x t y * labelTest N f y ∂base d) =
      ∑ a, ∫ p, signedGrid C d ε N x t f a p ∂volume.prod volume := by
  have h := w.quantum_density x t
  let F (y : Label d) := quantumRate C d ε N x t y * labelTest N f y
  have hi : Integrable F (base d) := by
    refine (h.integrable.mul_const L).mono'
      (h.measurable.mul (labelTest_measurable N hf)).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg y)]
    exact mul_le_mul_of_nonneg_left (hl _ _) (h.nonneg y)
  have hg := Measure.ae_count_iff.mp hi.prod_right_ae
  change (∫ y, F y ∂base d) = _
  rw [integral_prod _ hi, integral_count, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (integral_finsetSum Finset.univ (f := fun s p => F ((a, s), p))
    (fun s _ => hg (a, s))).symm

lemma zero_grid (x t : ℝ) (f : RowIndex d × Bool → ℝ → ℝ)
    (a : Fin (d - 1)) (p : ℝ × ℝ) (hp : ⌊N * p.1⌋₊ = 0) :
    signedGrid C d ε N x t f a p = 0 := by
  have h : ¬ inCell ε N p.1 := by
    intro g
    have h₀ := g.1
    rw [hp, Nat.cast_zero] at h₀
    linarith [w.wide]
  have h₁ := (weights_zero C d (height a) 0 w.positive w.scale h p.2).1
  have h₂ := (weights_zero C d (height a) 1 w.positive w.scale h p.2).1
  rw [signedGrid_eq]
  simp [quantum, h₁, h₂]

lemma apply_test [NeZero (d - 1)] (x t : ℝ) (hf : Measurable (Function.uncurry f))
    (hl : ∀ i u, |f i u| ≤ L) :
    let ρ := law d w.bounds.one ε x t
    (ρ.mass : ℝ) * (∫ z, (under (quantumRate C d ε N x t)).indicator
      (fun y => f (markIndex w.positive N y) (N * rapidity y)) z
      ∂(ρ.normalize : Measure (Mark d))) =
      ∑ a, ∫ p, signedGrid C d ε N x t f a p ∂volume.prod volume := by
  have he : (under (quantumRate C d ε N x t)).indicator
      (fun y => f (markIndex w.positive N y) (N * rapidity y)) =
      (under (quantumRate C d ε N x t)).indicator (fun p => labelTest N f p.1) := by
    funext p
    by_cases hp : p ∈ under (quantumRate C d ε N x t)
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, markIndex, width, w.active_label hp]
      rfl
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
  dsimp only
  rw [he, ← w.combine_signs x t hf hl]
  exact (majorant_density d w.bounds.one ε x t).selected_integral (w.quantum_density x t)
    (w.quantum_le x t) (labelTest N f) (labelTest_measurable N hf) (fun _ => hl _ _)

end Window

end Kpz.Profile.Scatter.Cell
