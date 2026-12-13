import Kpz.Profile.ScatterPrimitive

/-!
# The rectangular quadratic identity on the highest vector

In the transposed convention the uncentered matrix satisfies
X² = (s − a) X + a s. The Lie brackets
move a generator across the intermediate index. Each occupied colour
then contributes exactly one copy of the commutator correction.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}

lemma occupied_count (ha : a ≤ d) :
    (Finset.univ.filter fun k : Fin d => k.val < a).card = a := by
  conv_rhs => rw [← Finset.card_range a]
  refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
  · intro i _ j _ he
    exact Fin.ext he
  intro k hk
  have h := Finset.mem_range.mp hk
  exact ⟨⟨k, h.trans_le ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

namespace Primitive

variable (R : Primitive ι d a s)

lemma square_summand (i j k : Fin d) :
    (R.X i k * R.X k j) *ᵥ R.ξ =
      (if i = k then (s : ℂ) • (R.X i j *ᵥ R.ξ) else 0) +
      if k.val < a then
        (if i = j then (s : ℂ) • R.ξ else 0) - R.X i j *ᵥ R.ξ
      else 0 := by
  by_cases hk : k.val < a
  · have hb := R.bracket i k k j
    rw [ite_eq_left rfl] at hb
    rw [ite_eq_left hk, ← sub_add_cancel (R.X i k * R.X k j) (R.X k j * R.X i k), hb,
      add_mulVec, sub_mulVec, ← mulVec_mulVec, R.hw.inside k hk i]
    rw [add_comm]
    congr 1
    · by_cases hik : i = k
      · subst i
        rw [ite_eq_left rfl, ite_eq_left rfl, mulVec_smul]
      rw [ite_eq_right hik, ite_eq_right hik, mulVec_zero]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij, R.hw.inside k hk k, ite_eq_left rfl]
    rw [ite_eq_right hij, ite_eq_right hij, zero_mulVec]
  rw [← mulVec_mulVec, R.hw.outside k (not_lt.mp hk), mulVec_zero, ite_eq_right hk, add_zero]
  by_cases hik : i = k
  · subst i
    simp [R.hw.outside k (not_lt.mp hk)]
  simp [hik]

lemma square_vector (ha : a ≤ d) (i j : Fin d) :
    (R.X * R.X) i j *ᵥ R.ξ =
      ((s : ℂ) - a) • (R.X i j *ᵥ R.ξ) +
        (if i = j then ((a : ℂ) * s) • R.ξ else 0) := by
  rw [Matrix.mul_apply, sum_mulVec]
  simp_rw [R.square_summand]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
    ← Finset.sum_filter, Finset.sum_const, occupied_count ha]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  by_cases h : i = j <;> simp only [h, ite_true, ite_false] <;> module

end Primitive

end Kpz.Profile.Scatter
