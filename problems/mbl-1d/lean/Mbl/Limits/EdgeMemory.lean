module

public import Mbl.Limits.EdgeAverages

/-!
# The two orders of limits for the open Ising chain

At fixed positive coupling strength and with nonzero fields the finite
chains have no edge plateau. Taking the thermodynamic limit first gives
the reciprocal of the squared profile norm. This expression is zero for
a divergent sum, in accordance with Lean's conventions for the sum and
the reciprocal.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter MeasureTheory Finset Mbl.Memory Mbl.Memory.Ising Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Edge

variable {h J : ℕ → ℝ} {M : ℝ}

lemma two_limits {f : ℝ → ℝ} {b c : ℕ → ℝ} {z : ℝ} (d : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 z)) (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ m, 0 < m → ∀ T, 0 < T → |f T - b m| ≤ c m + d m / T) :
    Tendsto f atTop (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hu : Tendsto (fun m => c m + |b m - z|) atTop (𝓝 0) := by
    simpa using hc.add (hb.sub_const z).abs
  obtain ⟨m, hm, he⟩ := ((eventually_gt_atTop 0).and
    (hu.eventually (gt_mem_nhds hε))).exists
  change c m + |b m - z| < ε at he
  have ht : Tendsto (fun T : ℝ => d m / T) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ht.eventually (gt_mem_nhds (sub_pos.mpr he))] with T hT hδ
  change d m / T < ε - (c m + |b m - z|) at hδ
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_sub_le _ (b m) _)
    (by linarith [h m hm T hT])

variable (hb : Bounded h J M) (hJ : ∀ j, J j ≠ 0)
include hb hJ

/-- A square-summable edge profile gives strictly positive memory. -/
theorem summable_plateau (hs : Summable fun j => r h J j ^ 2) :
    Tendsto (avg (half h J 0)) atTop (𝓝 (fullMass h J)⁻¹) := by
  have hp : 0 < fullMass h J := lt_of_lt_of_le zero_lt_one (fullMass_one hs)
  have hm : Tendsto (mass h J) atTop (𝓝 (fullMass h J)) := hs.tendsto_sum_tsum_nat
  refine two_limits (b := fun m => 1 / mass h J m)
    (c := fun m => √(fullMass h J - mass h J m) / mass h J m) (timeCost h J)
    ?_ ?_ (fun _ hm _ hT => average_tail hb hJ hs hm hT)
  · simpa only [one_div] using hm.inv₀ hp.ne'
  · have ht := (hm.const_sub (fullMass h J)).sqrt.div hm hp.ne'
    rw [sub_self, Real.sqrt_zero, zero_div] at ht
    exact ht

/-- When the profile is not square summable the edge plateau vanishes. -/
theorem divergent_plateau (hs : ¬ Summable fun j => r h J j ^ 2) :
    Tendsto (avg (half h J 0)) atTop (𝓝 0) := by
  have hm : Tendsto (mass h J) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => sq_nonneg (r h J j))).mp hs
  refine two_limits (b := fun _ => 0) (c := fun m => 1 / √(mass h J m))
    (timeCost h J) tendsto_const_nhds
    ((Real.tendsto_sqrt_atTop.comp hm).const_div_atTop 1) ?_
  intro m hm T hT
  simpa using average_abs hb hJ hm hT

/-- Exact half-line plateau, including the divergent case. Zero transverse
fields are allowed in this statement. -/
theorem half_plateau :
    Tendsto (avg (half h J 0)) atTop (𝓝 (∑' j, r h J j ^ 2)⁻¹) := by
  by_cases hs : Summable fun j => r h J j ^ 2
  · exact summable_plateau hb hJ hs
  · rw [tsum_eq_zero_of_not_summable hs, _root_.inv_zero]
    exact divergent_plateau hb hJ hs

/-- Edge memory for open chains of bounded coefficients. The finite plateau
is identically zero, whereas the limiting correlation has the indicated
time average. The thermodynamic convergence is locally uniform in time. -/
theorem edge_memory (hh : ∀ j, h j ≠ 0) :
    (∀ n, plateau (H_hermitian n h J) (Z n 0) = 0) ∧
    TendstoLocallyUniformly (fun n => corr (H n h J) (Z n 0)) (half h J 0) atTop ∧
    (∀ T, Tendsto (fun n => meanCorr (H n h J) (Z n 0) T) atTop
      (𝓝 (avg (half h J 0) T))) ∧
    Tendsto (avg (half h J 0)) atTop (𝓝 (∑' j, r h J j ^ 2)⁻¹) := by
  refine ⟨fun n => finite_plateau h J n (fun i _ => hh i), edge_uniform hb, ?_,
    half_plateau hb hJ⟩
  intro T
  have ht := avg_tendsto hb 0 T
  simp_rw [edge_corr] at ht
  exact ht

end Edge

end Mbl.Limits
