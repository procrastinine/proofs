import Kpz.Profile.WaveDerivative

/-!
# A discrete conservation law for the Green weights

The second coordinate of a row index starts at zero. A current through
edge n therefore pairs widths n+1 and n+2. The comparison with a finite
band is an exact sum of local discrepancies. In particular the current
does not depend on the choice of cutoff or on the two scales.
-/

noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet

open Scatter.Cell

def previous (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => f n

def divergence (f : ℕ → ℝ) (n : ℕ) := f n - previous f n

/-- The error at either end is given by two boundary currents. -/
lemma telescope (c x y : ℕ → ℝ) (m : ℕ) :
    (∑ n ∈ Finset.range m,
      ((previous c n - c n) * previous x n + (c (n+1) - c n) * y n)) =
    (∑ n ∈ Finset.range m, c n * divergence (x-y) n) -
      previous c m * previous x m + c m * previous y m := by
  induction m with
  | zero => simp [previous]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have he : previous (x-y) m = previous x m - previous y m := by
      cases m <;> simp [previous]
    rw [show divergence (x-y) m = (x-y) m - previous (x-y) m by rfl, he]
    simp only [previous, Pi.sub_apply]
    ring

variable {M : ℝ}

def mask (C : Cutoff) (M : ℝ) (n : ℕ) := C.atScale M (n+1)

lemma mask_range (C : Cutoff) (M : ℝ) (n : ℕ) : mask C M n ∈ Icc 0 1 :=
  C.range _

lemma mask_zero (C : Cutoff) (hm : 4 ≤ M) : mask C M 0 = 1 :=
  C.scale_left (positive_scale hm) (by norm_num; linarith)

lemma mask_right (C : Cutoff) (hm : 4 ≤ M) :
    mask C M ⌊3*M⌋₊ = 0 ∧ previous (mask C M) ⌊3*M⌋₊ = 0 := by
  have ht := Nat.lt_floor_add_one (3*M)
  constructor
  · exact C.scale_right (positive_scale hm) (by linarith)
  generalize ⌊3*M⌋₊ = n at *
  cases n with
  | zero => rfl
  | succ n =>
    rw [previous, mask]
    apply C.scale_right (positive_scale hm)
    rw [Nat.cast_succ] at ht
    linarith

/-- For one height, the band is the masked sum of the differences
of the net flux through adjacent edges. -/
theorem mask_telescope (C : Cutoff) (hm : 4 ≤ M) (x y : ℕ → ℝ) :
    (∑ n ∈ Finset.range ⌊3*M⌋₊, ((previous (mask C M) n - mask C M n) *
      previous x n + (mask C M (n+1) - mask C M n) * y n)) =
    ∑ n ∈ Finset.range ⌊3*M⌋₊, mask C M n * divergence (x-y) n := by
  rw [telescope, (mask_right C hm).1, (mask_right C hm).2]
  ring

def source (t : ℝ) (n : ℕ) := if n = 0 then t else 0

lemma source_sum (C : Cutoff) (hm : 4 ≤ M) (t : ℝ) :
    (∑ n ∈ Finset.range ⌊3*M⌋₊, mask C M n * source t n) = t := by
  have hh : 0 < ⌊3*M⌋₊ := Nat.floor_pos.mpr (by linarith)
  simp [source, Finset.mem_range, hh, mask_zero C hm]

end Kpz.Profile.Cut.Jet
