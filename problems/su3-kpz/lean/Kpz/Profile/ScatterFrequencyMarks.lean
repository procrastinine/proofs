import Kpz.Profile.ScatterRowTests
import Kpz.Profile.ScatterSubgraph

/-!
# A finite distribution for the truncated frequency

Here the width is already discrete. The mark consists of the row
index, the unscaled rapidity and a coordinate below the absolute
frequency coefficient. For points off the support of this measure
the index and rapidity are clipped to the allowed ranges.
-/

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Scatter.Cell.Frequency

abbrev Point (d : ℕ) := RowIndex d × ℝ
abbrev Mark (d : ℕ) := Point d × ℝ

variable {C : Cutoff} {d : ℕ} {M N B U : ℝ}

def strip (d : ℕ) (U : ℝ) : Set (Point d) := Prod.snd ⁻¹' Icc (-U) U

lemma strip_measurable (d : ℕ) (U : ℝ) : MeasurableSet (strip d U) :=
  measurable_snd measurableSet_Icc

def rate (C : Cutoff) (d : ℕ) (M N U : ℝ) :=
  (strip d U).indicator (fun p => |rowWeight C M N 0 1 p.1 p.2|)

lemma rate_density (hb : UniformBounds C d B) (hm : 4 ≤ M) (N U : ℝ) :
    Density (Cut.rowMeasure d) (rate C d M N U) :=
  ⟨(rowWeight_measurable C d M N 0 1).abs.indicator (strip_measurable d U),
    Set.indicator_nonneg (fun _ _ => abs_nonneg _),
    (rowWeight_integrable hb hm N 0 1).abs.indicator (strip_measurable d U)⟩

def clip (U v : ℝ) := min U (max (-U) v)

def position (M : ℝ) (i : RowIndex d) : RowIndex d :=
  if (i.2 : ℝ) + 1 ∈ Icc (M - 1) (2 * M + 1) then i else (i.1, ⌊M⌋₊ - 1)

def index (C : Cutoff) (M N : ℝ) (p : Point d) : RowIndex d × Bool :=
  (position M p.1, decide (0 ≤ rowWeight C M N 0 1 p.1 p.2))

lemma clip_eq {v : ℝ} (h : v ∈ Icc (-U) U) : clip U v = v := by
  rw [clip, max_eq_right h.1, min_eq_right h.2]

lemma clip_bound (hu : 0 ≤ U) (v : ℝ) : |clip U v| ≤ U :=
  abs_le.mpr ⟨le_min (neg_le_self hu) (le_max_left _ _), min_le_left _ _⟩

lemma clip_measurable (U : ℝ) : Measurable (clip U) := by unfold clip; fun_prop

lemma position_width (hm : 4 ≤ M) (i : RowIndex d) :
    M ≤ (((position M i).2 + 1 : ℕ) : ℝ) + 1 ∧
      (((position M i).2 + 1 : ℕ) : ℝ) + 1 ≤ 3 * M := by
  unfold position
  split_ifs with h
  · rw [Nat.cast_succ]
    constructor <;> linarith [h.1, h.2]
  have hs : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by simpa using show 1 ≤ M by linarith)
  rw [Nat.sub_add_cancel hs]
  exact ⟨(Nat.lt_floor_add_one _).le, by linarith [Nat.floor_le (positive_scale hm).le]⟩

lemma index_measurable (C : Cutoff) (d : ℕ) (M N : ℝ) :
    Measurable (index (d := d) C M N) :=
  ((Measurable.of_discrete (f := position (d := d) M)).comp measurable_fst).prodMk
    (measurable_orientation (rowWeight_measurable C d M N 0 1))

lemma on_support (hm : 4 ≤ M) {p : Point d} (h : rate C d M N U p ≠ 0) :
    clip U p.2 = p.2 ∧ position M p.1 = p.1 := by
  have hs : p ∈ strip d U := by
    by_contra hz
    exact h (Set.indicator_of_notMem hz _)
  refine ⟨clip_eq hs, ?_⟩
  have he : (p.1.2 : ℝ) + 1 ∈ Icc (M - 1) (2 * M + 1) := by
    by_contra hz
    apply h
    rw [rate, Set.indicator_of_mem hs, rowWeight_zero C (positive_scale hm) hz, abs_zero]
  rw [position, ite_eq_left he]

end Kpz.Profile.Scatter.Cell.Frequency
