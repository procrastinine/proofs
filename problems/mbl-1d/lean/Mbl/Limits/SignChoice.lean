module

public import Mbl.TraceBasis.Selection
public import Mbl.Memory.Sign

/-!
# Optimal signs with a prescribed multiplicity

Fix a list of numbers between minus one and one. If their sum is the
trace of a sign matrix, assign the plus signs to the largest entries
with that multiplicity. A threshold argument proves optimality even
among all fractional assignments with the same sum.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Matrix Mbl.Memory Finset
open scoped Matrix.Norms.L2Operator

namespace Signs

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ}

lemma unrestricted (a : ι → ℝ) (hb : ∀ i, |b i| ≤ 1) :
    ∑ i, a i * b i ≤ ∑ i, |a i| := by
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb i)

lemma unrestricted_eq (a : ι → ℝ) :
    ∑ i, a i * nearestSign (a i) = ∑ i, |a i| := by
  refine sum_congr rfl fun i _ => ?_
  unfold nearestSign
  split
  · next hi => rw [mul_one, abs_of_nonneg hi]
  · next hi => rw [mul_neg_one, abs_of_neg (lt_of_not_ge hi)]

/-- A threshold choice on the whole polytope of contractions of fixed trace. -/
theorem prescribed (ha : ∀ i, |a i| ≤ 1) {k : ℕ}
    (hk : ∑ i, (a i + 1) / 2 = (k : ℝ)) :
    ∃ s : ι → ℝ, (∀ i, s i * s i = 1) ∧ (∑ i, s i = ∑ i, a i) ∧
      ∀ b : ι → ℝ, (∀ i, |b i| ≤ 1) → (∑ i, b i = ∑ i, a i) →
        ∑ i, a i * b i ≤ ∑ i, a i * s i := by
  classical
  let f (i : ι) := (a i + 1) / 2
  have h0 (i : ι) : 0 ≤ f i := by unfold f; linarith [(abs_le.mp (ha i)).1]
  have h1 (i : ι) : f i ≤ 1 := by unfold f; linarith [(abs_le.mp (ha i)).2]
  have hf : (k : ℝ) ≤ ∑' i, f i := by rw [tsum_fintype]; exact hk.ge
  obtain ⟨S, hS, t, ht, ht'⟩ := TraceBasis.largest h0 h1 (hasSum_fintype f).summable k hf
  let s (i : ι) : ℝ := if i ∈ S then 1 else -1
  have hs : ∑ i, s i = ∑ i, a i := by
    have he : ∑ i, (s i + 1) / 2 = (k : ℝ) := by
      calc
        _ = ∑ i, if i ∈ S then (1:ℝ) else 0 := by
          refine sum_congr rfl fun i _ => ?_
          unfold s
          split <;> norm_num
        _ = _ := by rw [← sum_filter]; simp [hS]
    rw [← sum_div, sum_add_distrib] at hk he
    linarith
  refine ⟨s, fun i => by unfold s; split <;> norm_num, hs, fun b hb hb' => ?_⟩
  have he (i : ι) : (a i - (2*t - 1)) * b i ≤ (a i - (2*t - 1)) * s i := by
    by_cases hi : i ∈ S
    · have hi' : t ≤ (a i + 1) / 2 := ht i hi
      rw [show s i = 1 by simp [s, hi]]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hb i)).2 (by linarith)
    · have hi' : (a i + 1) / 2 ≤ t := ht' i hi
      rw [show s i = -1 by simp [s, hi]]
      exact mul_le_mul_of_nonpos_left (abs_le.mp (hb i)).1 (by linarith)
  have hu := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hb', hs] at hu
  linarith only [hu]

end Signs

end Mbl.Limits
