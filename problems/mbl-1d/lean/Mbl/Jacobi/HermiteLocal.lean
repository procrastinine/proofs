module

public import Mbl.Jacobi.HermiteBounds

/-!
# Quantitative local division at a node

If a denominator is bounded away from zero at a node, matching the
first k Taylor coefficients is a triangular linear system. Its inverse
depends only on those k coefficients and the constant term.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace Mbl.Jacobi.Hermite

variable {p q : ℝ[X]} {r u : ℝ} {k : ℕ}

/-- A per-coefficient cost for local division at order k. -/
def divisionCost (k : ℕ) (u : ℝ) : ℝ := 1 + u + k * u ^ 2

lemma divisionCost_one (k : ℕ) (hu : 0 ≤ u) : 1 ≤ divisionCost k u :=
  (le_add_of_nonneg_right hu).trans (le_add_of_nonneg_right (by positivity))

private lemma correction_le (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hp : Early p k r) (hq : Early q k u) (h0 : 1 ≤ u * |q.coeff 0|)
    {j : ℕ} (hj : j < k) {b : ℝ[X]} (hb : Bound b (r * divisionCost k u ^ j)) :
    r * divisionCost k u ^ j + |(p - q*b).coeff j / q.coeff 0| ≤
      r * divisionCost k u ^ (j+1) := by
  let d := divisionCost k u
  have hd : 1 ≤ d := divisionCost_one k hu
  have hl : r ≤ r * d^j := le_mul_of_one_le_right hr (one_le_pow₀ hd)
  have hq0 : q.coeff 0 ≠ 0 := by
    intro hz
    norm_num [hz] at h0
  have hdiv (x : ℝ) : |x / q.coeff 0| ≤ u * |x| := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hq0), mul_right_comm]
    exact le_mul_of_one_le_left (abs_nonneg _) h0
  have hdiff : |(p - q*b).coeff j| ≤ r * d^j + k * (u * (r * d^j)) := by
    rw [coeff_sub]
    exact (abs_sub ..).trans (add_le_add ((hp j hj).trans hl) ((hq.mul (hb.early k)) j hj))
  refine (add_le_add le_rfl ((hdiv _).trans (mul_le_mul_of_nonneg_left hdiff hu))).trans_eq ?_
  rw [pow_succ]
  change r * d^j + u * (r * d^j + k * (u * (r * d^j))) = r * (d^j * (1 + u + k * u ^ 2))
  ring

private lemma solve_prefix (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hp : Early p k r) (hq : Early q k u) (h0 : 1 ≤ u * |q.coeff 0|)
    (j : ℕ) (hj : j ≤ k) :
    ∃ b : ℝ[X], (∀ m ≥ j, b.coeff m = 0) ∧ Bound b (r * divisionCost k u ^ j) ∧
      X ^ j ∣ p - q*b := by
  induction j with
  | zero => exact ⟨0, fun m _ => by simp, Bound.zero (by simpa using hr), by simp⟩
  | succ j ih =>
    obtain ⟨b, hb, hbound, hm⟩ := ih (by omega)
    let c := (p - q*b).coeff j / q.coeff 0
    refine ⟨b + monomial j c, ?_, ?_, ?_⟩
    · intro m h
      rw [coeff_add, hb m (by omega), coeff_monomial_of_ne _ (by omega), zero_add]
    · have hC : Bound (monomial j c) |c| := by
        intro m
        by_cases h : m = j
        · rw [h, coeff_monomial_same]
        · rw [coeff_monomial_of_ne _ h, abs_zero]
          exact abs_nonneg _
      exact (hbound.add hC).mono (correction_le hr hu hp hq h0 hj hbound)
    · rw [mul_add, ← sub_sub, X_pow_dvd_iff]
      intro m hmj
      rw [coeff_sub, ← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow']
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmj) with h | rfl
      · rw [ite_eq_right (not_le.mpr h), (X_pow_dvd_iff.mp hm) m h, sub_zero]
      · have hn : q.coeff 0 ≠ 0 := by
          intro hz
          norm_num [hz] at h0
        rw [ite_eq_left le_rfl, Nat.sub_self, coeff_mul_C, mul_div_cancel₀ _ hn, sub_self]

/-- Solve the first k equations of q b = p at zero, bounding the
unique solution polynomial of degree strictly less than k. -/
theorem solve (hk : 0 < k) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hp : Early p k r) (hq : Early q k u) (h0 : 1 ≤ u * |q.coeff 0|) :
    ∃ b : ℝ[X], b.natDegree < k ∧ Bound b (r * divisionCost k u ^ k) ∧
      X ^ k ∣ p - q*b := by
  obtain ⟨b, hdeg, hb, hd⟩ := solve_prefix hr hu hp hq h0 k le_rfl
  refine ⟨b, ?_, hb, hd⟩
  have : b.natDegree ≤ k - 1 := natDegree_le_iff_coeff_eq_zero.mpr
    fun m hm => hdeg m (by omega)
  omega

end Mbl.Jacobi.Hermite
