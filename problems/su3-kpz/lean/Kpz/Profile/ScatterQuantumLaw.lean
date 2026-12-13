import Kpz.Profile.ScatterMarkedTests
import Kpz.Profile.ScatterRowTests

/-!
# The exact quantum marginal of the coupled distribution

In one scaled cell the signed quantum density is N² times the
coefficient of the corresponding row. Integrating the cell and
changing rapidity to the unscaled variable cancels N². The result
is a sum over the original quantum row indices with their actual
signs and weights.
-/

noncomputable section

open Matrix Set MeasureTheory

namespace Kpz.Profile.Scatter.Cell

variable {C : Cutoff} {d : ℕ} {ε N R D B L : ℝ} {f : RowIndex d × Bool → ℝ → ℝ}

lemma quantum_row (C : Cutoff) (ε N x t r v : ℝ) (a : Fin (d - 1)) (k : ℕ)
    (hr : ⌊N * r⌋₊ = k + 1) :
    quantum C d (height a) ε N x t r v =
      N ^ 2 * rowWeight C (ε * N) N x t (a, k) (N * v) := by
  simp only [quantum, scaledWeight, rowWeight, height, hr, Nat.cast_add, Nat.cast_one,
    Fin.val_zero, Fin.val_one]
  ring

lemma grid_row (C : Cutoff) (ε : ℝ) (hn : 0 < N) (x t : ℝ)
    (f : RowIndex d × Bool → ℝ → ℝ) (a : Fin (d - 1)) (p : ℝ × ℝ) (k : ℕ)
    (hp : ⌊N * p.1⌋₊ = k + 1) :
    signedGrid C d ε N x t f a p =
      N ^ 2 * signedTest (rowWeight C (ε * N) N x t) f (a, k) (N * p.2) := by
  have h : 0 < N ^ 2 := by positivity
  rw [signedGrid_eq, quantum_row C ε N x t p.1 p.2 a k hp, hp, Nat.add_sub_cancel,
    abs_mul, abs_of_pos h, mul_assoc]
  simp only [signedTest, mul_nonneg_iff_of_pos_left h]

namespace Window

variable (w : Window C d B ε N)

include w

lemma integral_row (x t : ℝ) (hf : Measurable (Function.uncurry f))
    (hl : ∀ i u, |f i u| ≤ L) (a : Fin (d - 1)) :
    (∫ p, signedGrid C d ε N x t f a p ∂volume.prod volume) =
      ∑ k ∈ Finset.range ⌊3 * (ε * N)⌋₊, ∫ u, signedTest (rowWeight C (ε * N) N x t) f (a,k) u := by
  have hm : 1 ≤ ε * N := by linarith [w.wide]
  refine grid_integral w.scale
    (fun k => signedTest (rowWeight C (ε * N) N x t) f (a, k))
    (fun k => signedTest_rows w.bounds w.wide hf hl N x t (a, k)) ?_
    (w.zero_grid x t f a) (grid_row C ε w.scale x t f a)
  intro k hk u
  refine signedTest_zero C (positive_scale w.wide) ?_ N x t f u
  intro hs
  exact (not_lt_of_ge hk) (Finset.mem_range.mp
    (Finset.mem_product.mp (mem_rowSupport hm (i := (a,k)) hs)).2)

theorem samples [NeZero d] [NeZero (d - 1)] (Q : Matrix (Fin d) (Fin d) ℂ)
    (hR : 0 < R) (hD : 16 * d * B ≤ D) (x t : ℝ) :
    (w.distribution Q hR hD x t).Samples C := by
  intro f hf hL
  obtain ⟨L,hl⟩ := hL
  refine ⟨signedTest_rows w.bounds w.wide hf hl N x t, ?_⟩
  let g := signedTest (rowWeight C (ε * N) N x t) f
  have hm : 1 ≤ ε * N := by linarith [w.wide]
  have hz (i : RowIndex d) (hi : (i.2 : ℝ) + 1 ∉ Icc (ε * N - 1) (2 * (ε * N) + 1)) :
      (∫ u, g i u) = 0 := by
    rw [show g i = 0 from funext (signedTest_zero C (positive_scale w.wide) hi N x t f)]
    simp
  have he := w.apply_test x t hf hl
  dsimp only at he
  have hs := row_sum (f := fun i => ∫ u, g i u) hm hz
  rw [rowSupport, Finset.sum_product] at hs
  simp_rw [w.integral_row x t hf hl] at he
  exact (congrArg (HasSum (fun i => ∫ u, g i u)) he.symm).mp hs

end Window

end Kpz.Profile.Scatter.Cell
