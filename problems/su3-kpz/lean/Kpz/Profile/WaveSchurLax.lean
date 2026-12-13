module

public import Kpz.Profile.WaveSchurMoving
public import Kpz.Profile.WaveSchurTails
public import Kpz.Profile.WaveSchurPositive
public import Kpz.Profile.WavePainlevePair

/-!
# Normalization of the limiting pair from uniform tail bounds
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Ray

open Zoom
variable {ι : Type*} {A : Zoom ι} {y : ℝ} (B : Ray A y)


theorem cdf_limit :
    A.Shows (fun i => (A.grid i).cdf (B.t i)) (fun x => B.U x * B.V x) :=
  B.left_limit.mul B.right_limit

lemma order (s : ℝ) : 0 ≤ B.V s ∧ B.V s ≤ B.U s := by
  have hs := A.atSite_track s
  exact ⟨ge_of_tendsto (B.right_limit _ _ hs) (.of_forall fun i => (B.bounds i _).1),
    le_of_tendsto_of_tendsto (B.right_limit _ _ hs) (B.left_limit _ _ hs)
      (.of_forall fun i => (B.bounds i _).2)⟩

lemma tails {s : ℝ} (hs : 0 < s) :
    0 ≤ 1-B.U s*B.V s ∧ 1-B.U s*B.V s ≤ 2*Mesh.tailCost (cap y)*exp (-s) := by
  have ht := A.atSite_track s
  have hl := (B.cdf_limit _ _ ht).const_sub 1
  refine ⟨ge_of_tendsto hl (.of_forall fun i =>
    sub_nonneg.mpr ((A.grid i).cdf_le _ _)),?_⟩
  have he := (continuous_exp.continuousAt.tendsto.comp ht.neg).const_mul (2*Mesh.tailCost (cap y))
  apply le_of_tendsto_of_tendsto hl he
  filter_upwards [ht.eventually_const_lt hs,B.eventually_bounded] with i hi hbound
  exact (A.grid i).right_tail hbound hi.le

lemma normal : Tendsto (fun s => B.U s*B.V s) atTop (𝓝 1) := by
  have he := tendsto_exp_neg_atTop_nhds_zero.const_mul (2*Mesh.tailCost (cap y))
  rw [mul_zero] at he
  have h : Tendsto (fun s => 1-B.U s*B.V s) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_gt_atTop (0:ℝ)).mono (fun _ hs => (B.tails hs).1))
      ((eventually_gt_atTop (0:ℝ)).mono (fun _ hs => (B.tails hs).2)) he
  simpa using h.const_sub 1

/-- Every cluster point of the two coordinates solves the normalized
Lax equations for the positive decreasing Painlevé solution on this grid. -/
theorem lax : Painleve.Lax A.Q y B.U B.V :=
  ⟨B.first,B.second,fun s => (B.order s).1.trans (B.order s).2,
    fun s => (B.order s).1,B.growth,B.normal⟩

end Ray

end Kpz.Profile.Schur
