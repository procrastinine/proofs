import Kpz.Profile.ScatterCoupling

/-!
# Summing over the allowed rectangles

The width coordinate of a row index starts at zero, so a row of
width s has second coordinate s−1. All rows in the support of a
cutoff of scale M lie in a finite set of size at most 3dM.
-/

noncomputable section

open Set

namespace Kpz.Profile.Scatter.Cell

def rowSupport (d : ℕ) (M : ℝ) : Finset (RowIndex d) :=
  Finset.univ ×ˢ Finset.range ⌊3 * M⌋₊

variable {d : ℕ} {M D : ℝ} {f : RowIndex d → ℝ}

lemma mem_rowSupport (hm : 1 ≤ M) {i : RowIndex d}
    (hi : (i.2 : ℝ) + 1 ∈ Icc (M - 1) (2 * M + 1)) : i ∈ rowSupport d M := by
  rw [rowSupport, Finset.mem_product, Finset.mem_range]
  refine ⟨Finset.mem_univ _, Nat.le_floor ?_⟩
  rw [Nat.cast_succ]
  linarith [hi.2]

lemma rowSupport_card (d : ℕ) (hm : 1 ≤ M) : ((rowSupport d M).card : ℝ) ≤ 3 * d * M := by
  simp only [rowSupport, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Finset.card_range, Nat.cast_mul]
  calc
    _ ≤ (d : ℝ) * (3 * M) :=
      mul_le_mul (by exact_mod_cast Nat.sub_le d 1) (Nat.floor_le (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

lemma row_sum (hm : 1 ≤ M)
    (hz : ∀ i : RowIndex d, (i.2 : ℝ) + 1 ∉ Icc (M - 1) (2 * M + 1) → f i = 0) :
    HasSum f (∑ i ∈ rowSupport d M, f i) :=
  hasSum_sum_of_ne_finset_zero fun i hi => hz i (fun h => hi (mem_rowSupport hm h))

theorem row_sum_le (hm : 1 ≤ M) (hd : 0 ≤ D)
    (hz : ∀ i : RowIndex d, (i.2 : ℝ) + 1 ∉ Icc (M - 1) (2 * M + 1) → f i = 0)
    (hb : ∀ i, f i ≤ D) : Summable f ∧ (∑' i, f i) ≤ 3 * d * M * D := by
  have h := row_sum hm hz
  refine ⟨h.summable, h.tsum_eq.le.trans ?_⟩
  calc
    _ ≤ ∑ _i ∈ rowSupport d M, D := Finset.sum_le_sum (fun i _ => hb i)
    _ = ((rowSupport d M).card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (rowSupport_card d hm) hd

end Kpz.Profile.Scatter.Cell
