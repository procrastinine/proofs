import Kpz.Profile.ScatterRowSum

/-!
# Integrating the rounded cells

For a positive integer width the preimage of rounding down is one
half-open interval of length 1/N. Its length and the rapidity change
of variables supply the two inverse powers of N in the sampling law.
Width zero is excluded before the change of variables.
-/

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Scatter.Cell

variable {N : ℝ} {K : ℕ}

def grid (N : ℝ) (k : ℕ) := Ico (((k : ℝ) + 1) / N) (((k : ℝ) + 1 + 1) / N)

lemma grid_iff (hn : 0 < N) {k : ℕ} {r : ℝ} :
    r ∈ grid N k ↔ ⌊N * r⌋₊ = k + 1 := by
  rw [grid, mem_Ico, div_le_iff₀ hn, lt_div_iff₀ hn, mul_comm r,
    Nat.floor_eq_iff' (Nat.succ_ne_zero _), Nat.cast_succ]

lemma grid_mass (hn : 0 < N) (k : ℕ) : volume.real (grid N k) = N⁻¹ := by
  rw [grid, Real.volume_real_Ico, show ((k : ℝ) + 1 + 1) / N - (k + 1) / N = N⁻¹ by ring]
  exact max_eq_left (by positivity)

def onGrid (N : ℝ) (g : ℕ → ℝ → ℝ) (k : ℕ) (p : ℝ × ℝ) :=
  (grid N k).indicator (fun _ => N ^ 2) p.1 * g k (N * p.2)

lemma onGrid_integrable (hn : 0 < N) {g : ℕ → ℝ → ℝ} (k : ℕ) (hi : Integrable (g k)) :
    Integrable (onGrid N g k) (volume.prod volume) := by
  have hs : IntegrableOn (fun _ : ℝ => N ^ 2) (grid N k) :=
    integrableOn_const (by rw [grid, Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  exact (hs.integrable_indicator measurableSet_Ico).mul_prod
    ((integrable_comp_mul_left_iff (g k) hn.ne').mpr hi)

lemma onGrid_integral (hn : 0 < N) (g : ℕ → ℝ → ℝ) (k : ℕ) :
    (∫ p, onGrid N g k p ∂volume.prod volume) = ∫ u, g k u := by
  rw [show onGrid N g k = fun p : ℝ × ℝ =>
    (grid N k).indicator (fun _ => N ^ 2) p.1 * g k (N * p.2) by rfl,
    integral_prod_mul _ (fun v => g k (N * v)),
    integral_indicator_const _ (show MeasurableSet (grid N k) from measurableSet_Ico),
    grid_mass hn, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hn),
    smul_eq_mul, smul_eq_mul]
  field_simp

theorem grid_integral (hn : 0 < N) (g : ℕ → ℝ → ℝ)
    (hi : ∀ k, Integrable (g k)) (hz : ∀ k, K ≤ k → ∀ u, g k u = 0)
    {F : ℝ × ℝ → ℝ} (h₀ : ∀ p : ℝ × ℝ, ⌊N * p.1⌋₊ = 0 → F p = 0)
    (h₁ : ∀ (p : ℝ × ℝ) (k : ℕ), ⌊N * p.1⌋₊ = k + 1 → F p = N ^ 2 * g k (N * p.2)) :
    (∫ p, F p ∂volume.prod volume) = ∑ k ∈ Finset.range K, ∫ u, g k u := by
  have eq : F = fun p => ∑ k ∈ Finset.range K, onGrid N g k p := by
    funext p
    cases hk : ⌊N * p.1⌋₊ with
    | zero =>
      rw [h₀ p hk]
      refine (Finset.sum_eq_zero (fun k _ => ?_)).symm
      rw [onGrid, Set.indicator_of_notMem (show p.1 ∉ grid N k by rw [grid_iff hn, hk]; simp),
        zero_mul]
    | succ k =>
      rw [Finset.sum_eq_single k]
      · rw [h₁ p k hk, onGrid, Set.indicator_of_mem ((grid_iff hn).mpr hk)]
      · intro m _ hmk
        have hm : p.1 ∉ grid N m := by rw [grid_iff hn, hk]; omega
        rw [onGrid, Set.indicator_of_notMem hm, zero_mul]
      · intro h
        rw [onGrid, hz k (le_of_not_gt (h ∘ Finset.mem_range.mpr)), mul_zero]
  rw [eq, integral_finsetSum _ (fun k _ => onGrid_integrable hn k (hi k))]
  exact Finset.sum_congr rfl fun k _ => onGrid_integral hn g k

end Kpz.Profile.Scatter.Cell
