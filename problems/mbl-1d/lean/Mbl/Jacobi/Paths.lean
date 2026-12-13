module

public import Mbl.Jacobi.Estimates
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Products of denominators along nested intervals

A path grows by one site at each step, stopping at the boundary. To bound
a recursion started inside a volume of n sites, it is enough to consider
binary words of length n. No count of all subsets of all intervals is needed.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi

/-- A single denominator, truncated so that adding factors can only reduce
the product. -/
def gap (v : ℕ → ℝ) (i j : ℕ) : ℝ := min 1 |v i - v j|

lemma gap_nonneg (v : ℕ → ℝ) (i j : ℕ) : 0 ≤ gap v i j :=
  le_min zero_le_one (abs_nonneg _)

lemma gap_le_one (v : ℕ → ℝ) (i j : ℕ) : gap v i j ≤ 1 := min_le_left _ _

/-- Add a site on the left for true, on the right for false. -/
def pathWeight (v : ℕ → ℝ) (n : ℕ) (i j : ℕ) :
    (k : ℕ) → (Fin k → Bool) → ℝ
  | 0, _ => 1
  | k + 1, b =>
    if 1 ≤ i ∧ j ≤ n then
      gap v i j * if b 0 then
        pathWeight v n (i - 1) j k (fun r => b r.succ)
      else
        pathWeight v n i (j + 1) k (fun r => b r.succ)
    else 1

lemma pathWeight_bounds (v : ℕ → ℝ) (n i j k : ℕ) (b : Fin k → Bool) :
    0 ≤ pathWeight v n i j k b ∧ pathWeight v n i j k b ≤ 1 := by
  induction k generalizing i j with
  | zero => simp [pathWeight]
  | succ k ih =>
    have hm {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) :
        0 ≤ gap v i j * r ∧ gap v i j * r ≤ 1 :=
      ⟨mul_nonneg (gap_nonneg _ _ _) hr.1, (mul_le_of_le_one_right (gap_nonneg _ _ _) hr.2).trans
        (gap_le_one _ _ _)⟩
    rw [pathWeight]
    split
    · split <;> exact hm (ih _ _ _)
    · simp

/-- All denominator products for a given starting interval and remaining
number of steps admit a common lower bound. -/
def Nested (v : ℕ → ℝ) (n i j k : ℕ) (ω : ℝ) : Prop :=
  ∀ b : Fin k → Bool, ω ≤ pathWeight v n i j k b

variable {v : ℕ → ℝ} {n i j k : ℕ} {ω : ℝ}

lemma Nested.le_one (h : Nested v n i j k ω) : ω ≤ 1 :=
  (h (fun _ => false)).trans (pathWeight_bounds _ _ _ _ _ _).2

/-- The lower bound for each of the two next intervals is increased by
dividing by the common first denominator. -/
lemma Nested.step (h : Nested v n i j (k + 1) ω) (hω : 0 < ω)
    (hi : 1 ≤ i) (hj : j ≤ n) :
    0 < gap v i j ∧
    Nested v n (i - 1) j k (ω / gap v i j) ∧
    Nested v n i (j + 1) k (ω / gap v i j) := by
  have hL (b : Fin k → Bool) :
      ω ≤ gap v i j * pathWeight v n (i - 1) j k b := by
    simpa [pathWeight, hi, hj] using h (Fin.cons true b)
  have hR (b : Fin k → Bool) :
      ω ≤ gap v i j * pathWeight v n i (j + 1) k b := by
    simpa [pathWeight, hi, hj] using h (Fin.cons false b)
  have hp : 0 < gap v i j := by
    refine hω.trans_le ((hL (fun _ => false)).trans ?_)
    exact mul_le_of_le_one_right (gap_nonneg _ _ _) (pathWeight_bounds _ _ _ _ _ _).2
  refine ⟨hp, fun b => (div_le_iff₀ hp).mpr ?_, fun b => (div_le_iff₀ hp).mpr ?_⟩
  · rw [mul_comm]
    exact hL b
  · rw [mul_comm]
    exact hR b

end Mbl.Jacobi
