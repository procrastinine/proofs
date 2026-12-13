module

public import Mbl.Limits.EdgeMemory

/-!
# Geometrically decaying edge profiles

A common bound on the field-to-bond ratios ensures positive memory in
the half-line limit. In a finite chain the memory ultimately vanishes
when the fields are nonzero, but a pointwise lower bound persists on
an exponentially long time scale.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter MeasureTheory Finset Mbl.Memory Mbl.Memory.Ising Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Edge

variable {h J : ℕ → ℝ} {M a : ℝ} (hr : ∀ j, |h j / J j| ≤ a)
include hr

lemma r_bound (j : ℕ) : |r h J j| ≤ a ^ j := by
  induction j with
  | zero => simp [r]
  | succ j ih =>
    rw [r, mul_div_assoc, abs_mul, pow_succ]
    exact mul_le_mul ih (hr j) (abs_nonneg _) ((abs_nonneg _).trans ih)

variable (ha : a < 1)
include ha

/-- The normalizing sum is at most the geometric sum of squared ratios. -/
theorem geometric_profile :
    (Summable fun j => r h J j ^ 2) ∧ 1 - a^2 ≤ (fullMass h J)⁻¹ := by
  have hp := (abs_nonneg _).trans (hr 0)
  have hlt : a^2 < 1 := by nlinarith
  have hg := hasSum_geometric_of_lt_one (sq_nonneg a) hlt
  have hu (j : ℕ) : r h J j ^ 2 ≤ (a^2)^j := by
    rw [← sq_abs, ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (r_bound hr j) _
  have hs := Summable.of_nonneg_of_le (fun j => sq_nonneg (r h J j)) hu hg.summable
  have hm : fullMass h J ≤ (1-a^2)⁻¹ :=
    (hs.tsum_le_tsum hu hg.summable).trans_eq hg.tsum_eq
  have ht := (inv_le_inv₀ (inv_pos.mpr (sub_pos.mpr hlt))
    (lt_of_lt_of_le zero_lt_one (fullMass_one hs))).mpr hm
  exact ⟨hs, by simpa using ht⟩

variable (hJ : ∀ j, J j ≠ 0)
include hJ

/-- In length `n+1` the loss is bounded by twice the squared ratio plus
a term linear in time with exponentially small slope. -/
theorem geometric_finite (n : ℕ) (t : ℝ) :
    1 - 2*a^2 - 4 * |h n| * a^n * |t| ≤
      corr (H (n+1) h J) (Z (n+1) 0) t := by
  obtain ⟨hs, hp⟩ := geometric_profile hr ha
  have hm : mass h J (n+1) ≤ fullMass h J :=
    hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  have hm1 := mass_one h J (Nat.succ_pos n)
  have hmp := mass_pos h J (Nat.succ_pos n)
  have hi : 1 - a^2 ≤ 1 / mass h J (n+1) := by
    simpa only [one_div] using hp.trans
      ((inv_le_inv₀ (hmp.trans_le hm) hmp).mpr hm)
  have he : 4 * |h n| * |r h J n| * |t| / mass h J (n+1) ≤
      4 * |h n| * a^n * |t| := by
    apply (div_le_self (by positivity) hm1).trans
    gcongr
    exact r_bound hr n
  rw [← edge_corr]
  apply le_trans _ ((motion h J (n+1)).charge_lower hJ le_rfl t)
  rw [mul_sub, mul_one, sub_div]
  simp only [div_eq_mul_inv] at hi he ⊢
  linarith only [hi, he]

/-- The exact half-line plateau is at least `1-a²`. At every real
time the edge correlation is at least `1-2a²`. -/
theorem geometric_memory (hb : Bounded h J M) :
    Tendsto (avg (half h J 0)) atTop (𝓝 (fullMass h J)⁻¹) ∧
    1 - a^2 ≤ (fullMass h J)⁻¹ ∧
    ∀ t, 1 - 2*a^2 ≤ half h J 0 t := by
  obtain ⟨hs, hp⟩ := geometric_profile hr ha
  refine ⟨summable_plateau hb hJ hs, hp, fun t => ?_⟩
  apply le_trans _ (all_time hb hJ hs t)
  rw [div_eq_mul_inv]
  linarith

end Edge

end Mbl.Limits
