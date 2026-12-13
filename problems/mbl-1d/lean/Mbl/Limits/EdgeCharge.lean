module

public import Mbl.Limits.EdgeWeights

/-!
# Conservation on the half-line and all-time bounds

A square-summable profile has vanishing amplitude at the moving
endpoint. The partial overlaps therefore tend to one at each time.
Cauchy-Schwarz applied to the sum of the initial and evolved amplitudes
also gives a lower bound on the edge correlation at every time.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter MeasureTheory Finset Mbl.Memory Mbl.Memory.Ising Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Edge

variable {n m : ℕ} {h J : ℕ → ℝ} {M : ℝ}

/-- The normalization of the full edge profile. -/
def fullMass (h J : ℕ → ℝ) : ℝ := ∑' j, r h J j ^ 2

lemma fullMass_one (hs : Summable fun j => r h J j ^ 2) : 1 ≤ fullMass h J := by
  apply ge_of_tendsto hs.tendsto_sum_tsum_nat
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact mass_one h J hm

lemma plus_charge {a : ℕ → ℝ → ℝ} {t : ℝ} (hm : 0 < m)
    (ha : ∑ j ∈ range m, a j t ^ 2 ≤ 1) :
    (1 + charge h J a m t) ^ 2 ≤ mass h J m * (2 * (1 + a 0 t)) := by
  let v (j : ℕ) := if j = 0 then (1 : ℝ) else 0
  have he : ∑ j ∈ range m, r h J j * (v j + a j t) = 1 + charge h J a m t := by
    simp only [mul_add, sum_add_distrib, charge]
    congr 1
    simp [v, mul_ite, hm, r]
  have hv : ∑ j ∈ range m, (v j + a j t) ^ 2 ≤ 2 * (1 + a 0 t) := by
    have he' : ∀ j, (v j + a j t) ^ 2 = (if j = 0 then 1 + 2*a 0 t else 0) + a j t ^ 2 := by
      intro j
      by_cases hj : j = 0
      · subst j
        simp [v]
        ring
      · simp [v, hj]
    simp_rw [he']
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr hm)]
    linarith
  rw [← he]
  exact (sum_mul_sq_le_sq_mul_sq (range m) (r h J) (fun j => v j + a j t)).trans
    (mul_le_mul_of_nonneg_left hv (mass_nonneg h J m))

lemma Motion.charge_lower (p : Motion h J n) (hJ : ∀ j, J j ≠ 0) (hm : m+1 ≤ n) (t : ℝ) :
    2 * (1 - 2 * |h m| * |r h J m| * |t|) / mass h J (m+1) - 1 ≤ p.a 0 t := by
  have hd := (abs_le.mp (p.charge_bound hJ hm t)).1
  have hs := plus_charge (h := h) (J := J) (a := p.a) (Nat.succ_pos m) (p.a_square hm t)
  rw [sub_le_iff_le_add, div_le_iff₀ (mass_pos h J (Nat.succ_pos m))]
  nlinarith [sq_nonneg (charge h J p.a (m+1) t - 1)]

variable (hb : Bounded h J M)
include hb

lemma charge_norm (m : ℕ) (t : ℝ) :
    |charge h J (half h J) m t| ≤ √(mass h J m) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact (sum_mul_sq_le_sq_mul_sq (range m) (r h J) (fun j => half h J j t)).trans
    (mul_le_of_le_one_right (mass_nonneg h J m) (half_square hb m t))

lemma charge_diff (hm : m ≤ n) (t : ℝ) :
    |charge h J (half h J) n t - charge h J (half h J) m t| ≤
      √(mass h J n - mass h J m) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold charge mass
  rw [← sum_sdiff_eq_sub (range_mono hm), ← sum_sdiff_eq_sub (range_mono hm)]
  refine (sum_mul_sq_le_sq_mul_sq (range n \ range m) (r h J) (fun j => half h J j t)).trans
    (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) ?_)
  exact (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)).trans
    (half_square hb n t)

variable (hJ : ∀ j, J j ≠ 0) (hs : Summable fun j => r h J j ^ 2)
include hJ hs

/-- The full overlap is conserved without any gap assumptions. -/
theorem charge_tendsto (t : ℝ) :
    Tendsto (fun m => charge h J (half h J) m t) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  have hr : Tendsto (fun m => |r h J m|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hs.tendsto_atTop_zero.sqrt
  have ht : Tendsto (fun m => 2 * M * |r h J m| * |t|) atTop (𝓝 0) := by
    simpa using (hr.const_mul (2*M)).mul_const |t|
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) ht
  rw [Real.norm_eq_abs]
  apply (charge_bound hb hJ m t).trans
  gcongr
  exact hb.field _

/-- The charge truncation error is uniform in real time. -/
theorem charge_tail (m : ℕ) (t : ℝ) :
    |charge h J (half h J) m t - 1| ≤ √(fullMass h J - mass h J m) := by
  rw [abs_sub_comm]
  apply le_of_tendsto_of_tendsto ((charge_tendsto hb hJ hs t).sub_const
    (charge h J (half h J) m t)).abs (hs.tendsto_sum_tsum_nat.sub_const (mass h J m)).sqrt
  filter_upwards [eventually_ge_atTop m] with n hn
  exact charge_diff hb hn t

/-- At every time the edge correlation is at least twice the inverse
squared profile norm minus one. -/
theorem all_time (t : ℝ) : 2 / fullMass h J - 1 ≤ half h J 0 t := by
  have hu : 0 < fullMass h J := lt_of_lt_of_le zero_lt_one (fullMass_one hs)
  have hm : (1 + (1 : ℝ)) ^ 2 ≤ fullMass h J * (2 * (1 + half h J 0 t)) := by
    apply le_of_tendsto_of_tendsto ((charge_tendsto hb hJ hs t).const_add 1 |>.pow 2)
      (hs.tendsto_sum_tsum_nat.mul_const (2 * (1 + half h J 0 t)))
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact plus_charge (h := h) (J := J) (a := half h J) hm (half_square hb m t)
  rw [sub_le_iff_le_add, div_le_iff₀ hu]
  linarith

end Edge

end Mbl.Limits
