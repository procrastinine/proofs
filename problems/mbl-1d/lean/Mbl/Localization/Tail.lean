module

public import Mbl.Localization.Assignment

/-!
# Exponential tails of the assigned modes

At each site with a small geometric bound on the eigenfunction
correlator, the mode assigned by the global permutation has an
exponentially small absolute tail outside every centered interval.
The estimate has no factor depending on the size of the chain.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ}
    {H : Matrix I I ℝ} {d : ℝ} {i : I}

/-- Sum of a geometric bound over the complement of a centered window. -/
theorem sum_radius_tail (hp : Function.Injective p) (i : I) (R : ℕ)
    (hd : 0 ≤ d) (hd' : d < 1) :
    ∑ j ∈ Finset.univ \ window (distance p i) (2 * R), d ^ (radius p i j + 1) ≤
      4 * d ^ (R + 1) / (1 - d) := by
  let s := Finset.univ \ window (distance p i) (2 * R)
  let f := fun j => radius p i j - R
  have hfar (j : I) (hj : j ∈ s) : i ≠ j ∧ R ≤ radius p i j := by
    have h := mt mem_window.mpr (Finset.mem_sdiff.mp hj).2
    have hij : i ≠ j := by rintro rfl; simp at h
    have hr := (radius_bounds hp hij).2
    exact ⟨hij, by omega⟩
  have he (j : I) (hj : j ∈ s) : radius p i j + 1 = R + 1 + f j := by
    have h := (hfar j hj).2
    unfold f
    omega
  have hc (k : ℕ) : (s.filter fun j => f j = k).card ≤ 4 := by
    refine (Finset.card_le_card ?_).trans (radius_card hp i (R + k))
    intro j hj
    obtain ⟨hj, hf⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(hfar j hj).1.symm, Finset.mem_univ _⟩, ?_⟩
    have h := he j hj
    omega
  let n := s.sup f + 1
  have hn : ∀ j ∈ s, f j ∈ Finset.range n :=
    fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hj))
  calc
    _ = ∑ j ∈ s, d ^ (R + 1) * d ^ f j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [he j hj, pow_add]
    _ ≤ ∑ k ∈ Finset.range n, 4 * (d ^ (R + 1) * d ^ k) := by
      rw [← Finset.sum_fiberwise_of_maps_to' hn (fun k => d ^ (R + 1) * d ^ k)]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc k) (by positivity)
    _ ≤ _ := by
      simp only [← mul_assoc, ← Finset.mul_sum]
      rw [le_div_iff₀ (sub_pos.mpr hd'), mul_assoc, geom_sum_mul_neg]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg hd n))
        (by positivity : 0 ≤ 4 * d ^ (R + 1))).trans_eq (mul_one _)

/-- Summable amplitudes of the single mode assigned to the center. -/
theorem LocalizedAt.absolute_tail {U : Modes H} (h : LocalizedAt p i U d)
    (hp : Function.Injective p) (hd : 0 ≤ d) (hd' : d < 1) (hl : U.leakage i < 1) (R : ℕ) :
    ∑ j ∈ Finset.univ \ window (distance p i) (2 * R), |U.entry (U.assignment i) j| ≤
      32 * d ^ (R + 1) / (1 - d) := by
  have he (j : I) (hj : j ∈ Finset.univ \ window (distance p i) (2 * R)) : i ≠ j := by
    rintro rfl
    simp at hj
  refine (Finset.sum_le_sum fun j hj =>
    ((U.assigned i hl).pointwise hl j).trans
      (mul_le_mul_of_nonneg_left (h j (he j hj)) (by norm_num))).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_radius_tail hp i R hd hd') (by norm_num : (0 : ℝ) ≤ 4))
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end Mbl.Localization
