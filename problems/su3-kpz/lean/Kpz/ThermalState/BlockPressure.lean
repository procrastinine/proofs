import Kpz.ThermalState.BlockRatio
import Kpz.ThermalState.PairError

/-!
# Exponential convergence of the boundary free energy

The logarithm of a successive partition ratio is a boundary free
energy. Its sensitivity to the opposite end is exponentially small,
by approximating the relative weight near the first site and then
changing the far boundary. A uniform positive lower bound for the
ratio allows us to take logarithms.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {k t : ℕ} (η : Bond d) (β : ℝ)

theorem ratio_approx (ht : t < k) (hk : k ≤ n) :
    ‖((Z η β k / Z η β (k+1):ℝ):ℂ) -
        gibbs (bondEnergy η (bonds n k ∅)) β (boundaryRatio η β n t (by omega))‖ ≤
      localityFactor η β * (1/2)^t := by
  rw [← ratio_prefix η β (by omega : 0 < k) hk, ← gibbs_sub]
  exact (norm_gibbs_le _ _ _ (bondEnergy_herm _ _)).trans
    (by rw [norm_sub_rev]; exact boundaryRatio_error η β ht hk)

variable (B : Buffer (correctionBound η β))

theorem boundary_change (hg : 4*t+2 ≤ k) (hk : k ≤ n) :
    ‖gibbs (bondEnergy η (bonds n k ∅)) β (boundaryRatio η β n t (by omega)) -
      gibbs (bondEnergy η (bonds n n ∅)) β (boundaryRatio η β n t (by omega))‖ * B.q^t ≤
        B.change * correctionBound η β := by
  have ht := boundaryRatio_before η β t (by omega : 0 < n)
  have he : untilSite (univ : Finset (Fin n)) 0 (k+1) = bonds n k ∅ := by
    ext i
    simp only [untilSite, fromSite_zero, mem_filter, mem_univ, true_and,
      mem_bonds, notMem_empty, not_false_eq_true, and_true]
    omega
  have h := restriction_right η univ B (β := β) le_rfl ht
    (by omega : 0 < k+1) (by omega) (t := t) (by omega)
  rw [he, fromSite_zero] at h
  rw [bonds_full]
  exact h.trans (mul_le_mul_of_nonneg_left (boundaryRatio_norm _ _ _ _) B.change_pos.le)

theorem ratio_close (hk : k ≤ n) :
    |Z η β k / Z η β (k+1) - Z η β n / Z η β (n+1)| * B.q^(k/64) ≤
      (2+B.change) * correctionBound η β := by
  have hm := one_pos.trans_le (one_le_correctionBound η β)
  have hc := B.change_pos
  by_cases ht : k/64 = 0
  · rw [ht, pow_zero, mul_one]
    have h₁ := div_pos (Z_pos η β k) (Z_pos η β (k+1))
    have h₂ := div_pos (Z_pos η β n) (Z_pos η β (n+1))
    rw [abs_le]
    constructor <;> linarith [ratio_upper η β k, ratio_upper η β n, mul_nonneg hc.le hm.le]
  let t := k/64
  have hg : 4*t+2 ≤ k := by unfold t; omega
  have h₁ := ratio_approx η β (by omega : t < k) hk
  have h₂ := ratio_approx η β (by omega : t < n) le_rfl
  have h₃ := boundary_change η β B hg hk
  let X := boundaryRatio η β n t (by omega)
  let a := gibbs (bondEnergy η (bonds n k ∅)) β X
  let b := gibbs (bondEnergy η (bonds n n ∅)) β X
  rw [norm_sub_rev] at h₂
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
  refine (mul_le_mul_of_nonneg_right ((norm_sub_le_norm_sub_add_norm_sub _ a _).trans
    (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ b _).trans
      (add_le_add le_rfl h₂)))) (pow_nonneg B.qpos.le _)).trans ?_
  rw [add_mul, add_mul]
  refine (add_le_add le_rfl (add_le_add h₃ le_rfl)).trans ?_
  have h₄ : localityFactor η β * (1/2)^t * B.q^t ≤ localityFactor η β := by
    rw [mul_assoc, mul_comm ((1/2)^t)]
    exact mul_le_of_le_one_right (localityFactor_pos _ _).le (B.power_le_two _)
  change localityFactor η β * (1/2)^t * B.q^t +
    (B.change * correctionBound η β + localityFactor η β * (1/2)^t * B.q^t) ≤ _
  unfold correctionBound at *
  linarith [localityFactor_pos η β]

/-- Increment in the logarithm of the normalized partition function. -/
def increment (k : ℕ) := Real.log (Z η β (k+1)) - Real.log (Z η β k)

theorem increment_eq (k : ℕ) :
    increment η β k = -Real.log (Z η β k / Z η β (k+1)) := by
  rw [increment, Real.log_div (Z_pos _ _ _).ne' (Z_pos _ _ _).ne', neg_sub]

private theorem log_diff {a b M : ℝ} (hm : 0 < M) (ha : M⁻¹ ≤ a) (hb : M⁻¹ ≤ b) :
    |Real.log a - Real.log b| ≤ M * |a-b| := by
  have h (x y : ℝ) (hx : M⁻¹ ≤ x) (hy : M⁻¹ ≤ y) :
      Real.log x - Real.log y ≤ M * |x-y| := by
    have hx' := (inv_pos.mpr hm).trans_le hx
    have hy' := (inv_pos.mpr hm).trans_le hy
    rw [← Real.log_div hx'.ne' hy'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx' hy')).trans ?_
    rw [← div_self hy'.ne', ← sub_div, div_le_iff₀ hy', mul_right_comm M _ y, mul_comm M y]
    exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _)
      ((inv_le_iff_one_le_mul₀ hm).mp hy))
  exact abs_sub_le_iff.mpr ⟨h a b ha hb, by rw [abs_sub_comm a]; exact h b a hb ha⟩

theorem increment_close (hk : k ≤ n) :
    |increment η β k - increment η β n| ≤
      B.q * (correctionBound η β * ((2+B.change)*correctionBound η β)) * B.rho^k := by
  have hm := one_pos.trans_le (one_le_correctionBound η β)
  have hc := B.change_pos
  apply B.unweight (by positivity)
  rw [increment_eq, increment_eq, neg_sub_neg, abs_sub_comm]
  refine (mul_le_mul_of_nonneg_right (log_diff hm (ratio_lower η β k) (ratio_lower η β n))
    (pow_nonneg B.qpos.le _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ratio_close η β B hk) hm.le

end Kpz.ThermalState.Block
