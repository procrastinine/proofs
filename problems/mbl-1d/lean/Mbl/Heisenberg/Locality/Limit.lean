module

public import Mbl.Heisenberg.Locality.Line

/-!
# Limits under a uniform spatial approximation

The index set consists of all finite subsets of the line. A bound on
the cost of truncating a finite-volume quantity to a fixed neighborhood
gives a common limit along all exhaustions, uniformly on compact time
intervals.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator

open Filter
open scoped Topology

namespace Locality

variable {f : Finset ℤ → ℝ → ℝ} {S : ℕ → Finset ℤ} {C : ℝ}

/-- Error at time `t` after discarding everything outside `S n`. -/
def LocalApprox (f : Finset ℤ → ℝ → ℝ) (S : ℕ → Finset ℤ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (Γ : Finset ℤ), S n ⊆ Γ → ∀ t : ℝ,
    |f Γ t - f (S n) t| ≤ C * Real.exp (8 * |t|) * (1/2 : ℝ)^n

private theorem tends_zero (K : ℝ) :
    Tendsto (fun n : ℕ => K * (1/2 : ℝ)^n) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul K

theorem LocalApprox.tendsto (h : LocalApprox f S C) (t : ℝ) :
    Tendsto (fun Γ => f Γ t) atTop (𝓝 (limUnder atTop fun Γ => f Γ t)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff'.mpr (fun ε hε => ?_)))
  obtain ⟨n,hn⟩ := ((tends_zero (C * Real.exp (8 * |t|))).eventually
    (gt_mem_nhds hε)).exists
  exact ⟨S n, fun Γ hΓ => by rw [Real.dist_eq]; exact (h n Γ hΓ t).trans_lt hn⟩

theorem LocalApprox.error (h : LocalApprox f S C) (n : ℕ) (Γ : Finset ℤ)
    (hΓ : S n ⊆ Γ) (t : ℝ) :
    |f Γ t - limUnder atTop (fun Λ => f Λ t)| ≤
      2 * C * Real.exp (8 * |t|) * (1/2 : ℝ)^n := by
  have hh : |limUnder atTop (fun Λ => f Λ t) - f (S n) t| ≤
      C * Real.exp (8 * |t|) * (1/2 : ℝ)^n := by
    refine le_of_tendsto ((h.tendsto t).sub_const (f (S n) t)).abs ?_
    filter_upwards [eventually_ge_atTop (S n)] with Λ hΛ
    exact h n Λ hΛ t
  refine (abs_sub_le _ (f (S n) t) _).trans ?_
  rw [abs_sub_comm (f (S n) t)]
  refine (add_le_add (h n Γ hΓ t) hh).trans_eq ?_
  ring

theorem LocalApprox.uniform (h : LocalApprox f S C) (hC : 0 ≤ C) (T : ℝ) :
    TendstoUniformlyOn f (fun t => limUnder atTop fun Γ => f Γ t) atTop (Set.Icc (-T) T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := ((tends_zero (2 * C * Real.exp (8 * T))).eventually
    (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (S n)] with Γ hΓ
  intro t ht
  rw [dist_comm, Real.dist_eq]
  refine ((h.error n Γ hΓ t).trans ?_).trans_lt hn
  gcongr
  exact abs_le.mpr ht

theorem LocalApprox.continuous (h : LocalApprox f S C) (hC : 0 ≤ C)
    (hc : ∀ Γ, Continuous (f Γ)) :
    Continuous (fun t => limUnder atTop fun Γ => f Γ t) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h' := (h.uniform hC (|t|+1)).continuousOn
    ((Eventually.of_forall fun Γ => (hc Γ).continuousOn).frequently)
  exact h'.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))

end Locality

end Mbl.Heisenberg
