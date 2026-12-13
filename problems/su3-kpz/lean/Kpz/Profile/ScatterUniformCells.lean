import Kpz.Profile.ScatterCellComparison

/-!
# A common constant for every height and both Green functions

The dimension and the smooth cutoff are fixed once for the family of
Poisson measures. The bound is then uniform in width, scale and
rapidity, as well as in the height and the choice of derivative.
-/

noncomputable section

open Set

namespace Kpz.Profile.Scatter.Cell

variable {C : Cutoff} {d : ℕ} {B : ℝ}

lemma Bounds.mono {f : Point → ℝ} {B' : ℝ} (h : Bounds f B) (h' : B ≤ B') :
    Bounds f B' where
  positive := h.positive.trans h'
  smooth := h.smooth
  value p hp := (h.value p hp).trans h'
  derivative p hp := (h.derivative p hp).trans h'

def height {d : ℕ} (a : Fin (d - 1)) : ℕ := a.val + 1

lemma height_pos (a : Fin (d - 1)) : 1 ≤ height a := Nat.succ_pos _

lemma height_lt (a : Fin (d - 1)) : height a < d := by unfold height; omega

structure UniformBounds (C : Cutoff) (d : ℕ) (B : ℝ) : Prop where
  one : 1 ≤ B
  bound : ∀ a : Fin (d - 1), ∀ j : Fin 2, Bounds (weighted C d (height a) j) B

theorem uniform_bounds (C : Cutoff) (hd : 1 ≤ d) : ∃ B, UniformBounds C d B := by
  choose b hb using (fun i : Fin (d - 1) × Fin 2 =>
    cell_bounds C hd (height_pos i.1) i.2)
  have h (i) : 0 ≤ b i := zero_le_one.trans (hb i).positive
  refine ⟨1 + ∑ i, b i, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h i), ?_⟩
  intro a j
  apply (hb (a, j)).mono
  exact (Finset.single_le_sum (f := b) (fun i _ => h i) (Finset.mem_univ (a, j))).trans
    (le_add_of_nonneg_left zero_le_one)

lemma measurable_widthWeight (C : Cutoff) (d a : ℕ) (j : Fin 2) (M : ℝ) :
    Measurable (fun p : ℝ × ℝ => widthWeight C d a j M p.1 p.2) := by
  have hc := (C.scale_smooth M).continuous.measurable
  unfold widthWeight widthGreen rational denominator
  split_ifs <;> fun_prop

lemma measurable_scaledWeight (C : Cutoff) (d a : ℕ) (j : Fin 2) (ε N : ℝ) :
    Measurable (fun p : ℝ × ℝ => scaledWeight C d a j ε N p.1 p.2) := by
  have h : Measurable (fun p : ℝ × ℝ => ((⌊N * p.1⌋₊ : ℝ), N * p.2)) := by fun_prop
  have g := (measurable_widthWeight C d a j (ε * N)).comp h
  unfold scaledWeight
  exact g.const_mul _

lemma measurable_continuumWeight (C : Cutoff) (hd : 1 ≤ d) (j : Fin 2) {ε : ℝ} (he : 0 < ε) :
    Measurable (fun p : ℝ × ℝ => continuumWeight C d j ε p.1 p.2) := by
  let f := weighted C d 1 j
  let g (p : ℝ × ℝ) := limitValue f (p.1 / ε) (direction ε p.2) / (ε + |p.2|) ^ (4 + j.val)
  have hg : Measurable g := by
    have h : Measurable (dx (dx f)) :=
      measurable_fderiv_apply_const ℝ (dx f) (1, 0, 0, 0, 0)
    unfold g limitValue direction
    fun_prop
  have e : (fun p : ℝ × ℝ => continuumWeight C d j ε p.1 p.2) =
      {p : ℝ × ℝ | p.1 ∈ Icc ε (2 * ε)}.indicator g := by
    funext p
    by_cases hp : p.1 ∈ Icc ε (2 * ε)
    · rw [Set.indicator_of_mem (by exact hp)]
      exact continuum_at_ratio C hd (le_refl 1) j he
        ⟨(le_div_iff₀ he).mpr (by linarith [hp.1]), (div_le_iff₀ he).mpr (by linarith [hp.2])⟩ _
    rw [Set.indicator_of_notMem (by exact hp)]
    exact continuumWeight_zero C d j he hp _
  rw [e]
  exact hg.indicator (measurable_fst measurableSet_Icc)

end Kpz.Profile.Scatter.Cell
