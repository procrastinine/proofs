module

public import Mbl.Grain.Multiplier
public import Mbl.Memory.Spectrum

/-!
# An inverse for widely separated integer frequencies

The squared reciprocal differences have a small sum along each
row after grouping equal frequencies. A finite telescoping bound
works for arbitrary subsets of integer energies.
-/

@[expose] public section

noncomputable section

namespace Mbl.Grain

open Matrix Complex Mbl.Memory
open scoped Matrix.Norms.L2Operator

def cutoff (k : ℤ) : ℝ := 1 / max 32 (k : ℝ)
def dropAt (k : ℤ) : ℝ := cutoff (k-1) - cutoff k

theorem cutoff_mono : Antitone cutoff := by
  intro i j hij
  unfold cutoff
  exact one_div_le_one_div_of_le
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 32) (le_max_left _ _))
    (max_le_max_left _ (by exact_mod_cast hij))

theorem cutoff_range (k : ℤ) : cutoff k ∈ Set.Icc (0:ℝ) (1/32) := by
  unfold cutoff
  exact ⟨div_nonneg zero_le_one (le_max_of_le_left (by norm_num)),
    one_div_le_one_div_of_le (by norm_num) (le_max_left _ _)⟩

theorem dropAt_nonneg (k : ℤ) : 0 ≤ dropAt k :=
  sub_nonneg.mpr (cutoff_mono (by omega : k-1 ≤ k))

theorem dropAt_bound {k : ℤ} (hk : 33 ≤ k) :
    (1 / (k : ℝ))^2 ≤ dropAt k := by
  have h : 33 ≤ (k : ℝ) := by exact_mod_cast hk
  unfold dropAt cutoff
  push_cast
  rw [max_eq_right (by linarith : 32 ≤ (k:ℝ)-1), max_eq_right (by linarith : 32 ≤ (k:ℝ))]
  have ha : 0 < (k:ℝ) := by linarith
  have hb : 0 < (k:ℝ) - 1 := by linarith
  field_simp
  linarith

theorem dropAt_partial (s : Finset ℤ) (n : ℤ) (hn : ∀ k ∈ s, k ≤ n) :
    (∑ k ∈ s, dropAt k) ≤ 1 / 32 - cutoff n := by
  induction s using Finset.induction_on_max generalizing n with
  | empty =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (cutoff_range n).2
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    rw [Finset.sum_insert hnot]
    have hl := ih (a-1) (fun k h => by have := ha k h; omega)
    have hu := cutoff_mono (hn a (Finset.mem_insert_self _ _))
    unfold dropAt at *
    linarith

theorem dropAt_sum (s : Finset ℤ) : (∑ k ∈ s, dropAt k) ≤ 1 / 32 := by
  rcases s.eq_empty_or_nonempty with rfl|h
  · norm_num
  · exact (dropAt_partial s (s.max' h) fun k hk => Finset.le_max' s k hk).trans
      (sub_le_self _ (cutoff_range _).1)

theorem dropAt_inj (s : Finset ℤ) (f : ℤ → ℤ) (hf : Function.Injective f) :
    (∑ k ∈ s, dropAt (f k)) ≤ 1 / 32 := by
  rw [← Finset.sum_image hf.injOn]
  exact dropAt_sum _

def inverseFar (a k : ℤ) : ℂ :=
  if 33 ≤ a-k ∨ 33 ≤ k-a then (↑(1 / ((a:ℝ) - k)) : ℂ) else 0

theorem inverseFar_bound (a k : ℤ) :
    ‖inverseFar a k‖^2 ≤ dropAt (a-k) + dropAt (k-a) := by
  unfold inverseFar
  split
  · rename_i h
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rcases h with h|h
    · have v := dropAt_bound h
      rw [Int.cast_sub] at v
      exact v.trans (le_add_of_nonneg_right (dropAt_nonneg _))
    · have v := dropAt_bound h
      rw [Int.cast_sub, ← neg_sub (a:ℝ), div_neg, neg_sq] at v
      exact v.trans (le_add_of_nonneg_left (dropAt_nonneg _))
  · rw [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact add_nonneg (dropAt_nonneg _) (dropAt_nonneg _)

theorem inverseFar_sum (a : ℤ) (s : Finset ℤ) :
    (∑ k ∈ s, ‖inverseFar a k‖^2) ≤ (1/4:ℝ)^2 := by
  refine (Finset.sum_le_sum fun k _ => inverseFar_bound a k).trans ?_
  rw [Finset.sum_add_distrib]
  have h := dropAt_inj s (fun k => a-k) (by intro x y he; dsimp only at he; omega)
  have g := dropAt_inj s (fun k => k-a) (by intro x y he; dsimp only at he; omega)
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The norm of an operator supported at integer frequency differences
of magnitude at least 33 is bounded by one quarter the norm of the
corresponding difference with the left and right diagonal operators. -/
theorem integer_filter (k l : ι → ℤ) (Y : Matrix ι ι ℂ)
    (h : ∀ i j, Y i j ≠ 0 → 33 ≤ k i - l j ∨ 33 ≤ l j - k i) :
    ‖Y‖ ≤ 1/4 * ‖realDiag (fun i => k i) * Y - Y * realDiag (fun i => l i)‖ := by
  let s := Finset.univ.image l
  apply schur_by_columns l (s := s) (fun j => Finset.mem_image_of_mem l (Finset.mem_univ j))
    (fun i => inverseFar (k i)) _ (by norm_num) (fun i => inverseFar_sum _ s)
  intro i j
  rw [realDiag, realDiag, Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (Y i j), ← sub_mul]
  by_cases he : Y i j = 0
  · simp [he]
  · have hv := h i j he
    have hn : (k i : ℝ) - l j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k i ≠ l j by omega))
    rw [inverseFar, ite_eq_left hv, ← mul_assoc, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      one_div_mul_cancel hn, Complex.ofReal_one, one_mul]

end Mbl.Grain
