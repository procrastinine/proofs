module

public import Kpz.Profile.WaveSchurPicard

/-!
# Existence of the scalar flow for all nonnegative lengths

Each Picard difference is bounded by an exponential series term. The
coordinatewise limit is continuous and satisfies the integral equation.
Returning to the original coordinates gives a solution in the unit box.
-/

@[expose] public section

noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology

namespace Kpz.Profile.Schur

namespace Picard

def solution (i : ℕ) (x : ℝ) :=
  ∑' k, (iterate (k+1) i (max x 0) - iterate k i (max x 0))

lemma convergence (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => iterate n i x) atTop (𝓝 (solution i x)) := by
  have hs : Summable (fun k => iterate (k+1) i x - iterate k i x) :=
    Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr (summable_pow_div_factorial (2*x)))
      (fun k => increment k i x hx)
  rw [solution,max_eq_left hx]
  apply hs.tendsto_sum_tsum_nat.congr
  intro n
  simpa only [show iterate 0 i x = 0 from rfl,sub_zero] using
    Finset.sum_range_sub (fun k => iterate k i x) n

lemma regular (i : ℕ) (x y : ℝ) :
    ‖solution i y - solution i x‖ ≤ 2*‖max y 0-max x 0‖ := by
  have hlim (z : ℝ) : Tendsto (fun n => iterate (n+1) i (max z 0)) atTop (𝓝 (solution i z)) := by
    simpa only [solution,max_assoc,max_self,Function.comp_def] using
      (convergence i (le_max_right z 0)).comp (tendsto_add_atTop_nat 1)
  refine le_of_tendsto_of_tendsto' ((hlim y).sub (hlim x)).norm tendsto_const_nhds ?_
  intro n
  apply (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (derivative n i z).differentiableAt) _ (mem_univ _) (mem_univ _)
  intro z _
  rw [(derivative n i z).deriv]
  exact speed (iterate n) i z

lemma continuous_solution (i : ℕ) : Continuous (solution i) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
  have he := ((hc.tendsto x).sub_const (max x 0)).norm.const_mul 2
  simp only [sub_self,norm_zero,mul_zero] at he
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => regular i x y) he

lemma velocity_limit (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun k => rhs (iterate k) i x) atTop (𝓝 (rhs solution i x)) := by
  have h (j : ℕ) : Tendsto (fun k => coefficient (iterate k) x j) atTop
      (𝓝 (coefficient solution x j)) := by
    cases j with
    | zero => exact tendsto_const_nhds
    | succ j => exact (tangent _).continuousAt.tendsto.comp (convergence j hx)
  exact (h i).sub (h (i+2))

theorem solves (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    solution i x = ∫ t in (0:ℝ)..x, rhs solution i t := by
  have hh : Tendsto (fun k => ∫ t in (0:ℝ)..x, rhs (iterate k) i t)
      atTop (𝓝 (∫ t in (0:ℝ)..x, rhs solution i t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F:=fun k => rhs (iterate k) i) (fun _ => (2:ℝ))
      (.of_forall fun k => (continuous_rhs (continuous_iterate k) i).aestronglyMeasurable)
      (.of_forall fun k => .of_forall fun t _ => speed (iterate k) i t)
      (continuous_const.intervalIntegrable _ _) ?_
    rw [uIoc_of_le hx]
    exact .of_forall fun t ht => velocity_limit i ht.1.le
  exact tendsto_nhds_unique ((convergence i hx).comp (tendsto_add_atTop_nat 1)) hh

lemma flow_derivative (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (solution i) (rhs solution i x) (Ici 0) x :=
  (primitive continuous_solution i x).hasDerivWithinAt.congr (fun _ hz => solves i hz)
    (solves i hx)

theorem flow : ScalarFlow (coefficient solution) where
  boundary := fun _ _ => rfl
  initial := fun i => by simp [coefficient,solves i le_rfl]
  bounded := fun t _ i => bound solution t i
  deriv := fun t ht i => (tangent _).comp_hasDerivWithinAt t (flow_derivative i ht)

end Picard

theorem ScalarFlow.exists_unique :
    ∃ b, ScalarFlow b ∧ ∀ c, ScalarFlow c → ∀ L, 0 ≤ L → b L = c L :=
  ⟨_,Picard.flow,fun _ hc _ hL => Picard.flow.unique hc hL⟩

end Kpz.Profile.Schur
