import Gacs.SiteCircuit

/-!
# A single spin conditioned on an earlier record

Each alternative for the next read has the same circuit before the read,
and all final effects except one are fixed. Normalizing the actual
weights preserves the comparison with the ideal one-site probabilities.
-/

open Real Finset

noncomputable section

namespace Gacs.LocalWeights.ArrayCircuit.Read

variable {X E W I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
  [AddCommGroup W] [Module ℝ W] {P : Footprints ℕ X} {a : ℕ → ℝ}
  {c : ArrayCircuit P a E W} {n : ℕ} (d : I → c.Read n)

def observed (i : I) := (d i).globalRead (c.run n)

def conditional (i : I) := observed d i / ∑ j, observed d j

theorem normalizer (i : I) : 0 < ∑ j, observed d j :=
  lt_of_lt_of_le (show 0 < observed d i from (d i).positive)
    (single_le_sum (f := observed d) (fun j _ => (d j).positive.le) (mem_univ i))

theorem positive_conditional (i : I) : 0 < conditional d i :=
  div_pos (d i).positive (normalizer d i)

theorem normalized [Nonempty I] : ∑ i, conditional d i = 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  simp only [conditional, ← sum_div]
  exact div_self (normalizer d i).ne'

/-- Within the prescribed margin the estimate also holds for a rare
prefix. No probability of that prefix appears on the right. -/
theorem compare {x : X}
    (same : ∀ i j y, y ≠ x → (d i).effect y = (d j).effect y)
    (ref_sum : ∑ i, (d i).ref x = 1) (i : I) :
    exp (-4 * P.δ) * (d i).ref x ≤ conditional d i ∧
    conditional d i ≤ exp (4 * P.δ) * (d i).ref x := by
  have h (i j : I) : observed d i * (d j).ref x ≤
      exp (4 * P.δ) * (observed d j * (d i).ref x) :=
    (d i).change_one (d j) (same i j)
  have hu := sum_le_sum (s := univ) fun j _ => h i j
  have hl := sum_le_sum (s := univ) fun j _ => h j i
  rw [← mul_sum, ref_sum, mul_one, ← mul_sum, ← sum_mul] at hu
  rw [← sum_mul, ← mul_sum, ← mul_sum, ref_sum, mul_one] at hl
  unfold conditional
  constructor
  · rw [le_div_iff₀ (normalizer d i), neg_mul, exp_neg,
      inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (exp_pos _)]
    linarith
  · rw [div_le_iff₀ (normalizer d i)]
    linarith

end Gacs.LocalWeights.ArrayCircuit.Read
