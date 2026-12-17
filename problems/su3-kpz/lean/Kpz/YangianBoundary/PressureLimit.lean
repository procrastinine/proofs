import Kpz.YangianBoundary.Increment
import Kpz.YangianBoundary.Pressure

/-!
# Pressure splitting for a physical rational square

At rapidity zero the one-register comparison computes the ordinary
pressure by Cesàro averaging. For general rapidities it supplies
uniform incremental costs, from which the affine law in the number
of inserted factors and convexity in all flows follow.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Plan

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ u : ℝ)

def mixed (n j : ℕ) :=
  cell Q v μ (List.replicate (2*n) 0 ++ List.replicate j u)

def pressure (m : ℕ) (x : Flows) :=
  excess Q v μ 0 x + m * excess Q v μ u x

lemma pure_zero (x : Flows) : (cell Q v μ []).value x = 0 := by
  have e : word 2 (payload []) = [] := clear (fun i _ _ => by simp [payload])
  rw [cell,system_value]
  simp only [List.length_nil,e,interaction_nil,add_zero,sub_self]

lemma pure (x : Flows) :
    Tendsto (fun n : ℕ => (cell Q v μ (List.replicate n 0)).value x / (n:ℝ))
      atTop (𝓝 (excess Q v μ 0 x)) := by
  have h := (isolated_limit Q v μ 0 x).cesaro
  apply h.congr'
  filter_upwards with n
  let f := fun i => (cell Q v μ (List.replicate i 0)).value x
  have e (i : ℕ) : isolated Q v μ 0 i x = f (i+1) - f i := by
    rw [isolated,extra]
    unfold f
    rw [List.replicate_succ]
  simp only [e]
  rw [Finset.sum_range_sub]
  simp only [f,List.replicate_zero,pure_zero,sub_zero]
  ring

lemma base (x : Flows) :
    Tendsto (fun n : ℕ => (mixed Q v μ u n 0).value x / (n:ℝ))
      atTop (𝓝 (2 * excess Q v μ 0 x)) := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by show n ≤ 2*n; omega) tendsto_id
  refine (((pure Q v μ x).comp ht).const_mul 2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [mixed,List.replicate_zero,List.append_nil,Function.comp_apply,Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp

lemma mixed_step (x : Flows) (n j : ℕ) :
    (mixed Q v μ u n (j+1)).value x - (mixed Q v μ u n j).value x =
      extra Q v μ u (List.replicate (2*n) 0 ++ List.replicate j u) x := by
  rw [mixed,mixed,extra,List.replicate_succ]
  exact congrArg (· - _) (value_perm Q v μ List.perm_middle x)

theorem mixed_cost (x : Flows) :
    UniformCost id (fun n j => (mixed Q v μ u n j).value x) (excess Q v μ u x) := by
  intro m ε hε
  filter_upwards [uniform Q v μ u x m ε hε] with n hn j hj
  obtain ⟨l,hl,ha,he⟩ := packed_word u (m := m) (n := n) hj.le
  rw [mixed_step,← extra_perm Q v μ u he]
  exact hn l hl ha

def physical_splitting : Splitting (pressure Q v μ u) :=
  splitting id (mixed Q v μ u) (excess Q v μ 0) (excess Q v μ u)
    (eventually_gt_atTop 0) (base Q v μ u) (mixed_cost Q v μ u)

theorem excess_convex : ConvexOn ℝ Set.univ (excess Q v μ u) := by
  simpa [pressure] using (physical_splitting Q v μ u).excess

end Kpz.Yangian.BoundaryRow
