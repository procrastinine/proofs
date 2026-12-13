module

public import Kpz.Profile.WaveAngleStep

/-!
# Polygonal estimates for phase lifts

A continuous real argument has small increments on a sufficiently fine
mesh. Its total sine defect is then bounded by a sum of costs involving
only the points on the unit circle, with a logarithmic bound for the sum
of the weights.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace Kpz.Profile.Cut.Angle


def mesh (T : ℝ) (n j : ℕ) := T / ((n:ℝ)+1) * j

def weight (T : ℝ) (n j : ℕ) := ratio (mesh T n j) (mesh T n (j+1))

def sumCost (T : ℝ) (H : ℝ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), cost (weight T n j) (H (mesh T n j)) (H (mesh T n (j+1)))

variable {T : ℝ} {n j : ℕ}

@[simp] lemma mesh_zero (T : ℝ) (n : ℕ) : mesh T n 0 = 0 := by simp [mesh]

@[simp] lemma mesh_last (T : ℝ) (n : ℕ) : mesh T n (n+1) = T := by
  have h : (n:ℝ) + 1 ≠ 0 := by positivity
  rw [mesh,Nat.cast_succ,div_mul_cancel₀ _ h]

lemma mesh_strict (hT : 0 < T) (n : ℕ) : StrictMono (mesh T n) := by
  intro i j hij
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hij) (by positivity)

lemma mesh_mem (hT : 0 < T) (hj : j ≤ n+1) : mesh T n j ∈ Icc 0 T := by
  constructor
  · simpa only [mesh_zero] using (mesh_strict hT n).monotone (Nat.zero_le j)
  · simpa only [mesh_last] using (mesh_strict hT n).monotone hj

lemma mesh_order (hT : 0 < T) (hj : j ∈ Finset.range (n+1)) :
    0 ≤ mesh T n j ∧ mesh T n j < mesh T n (j+1) ∧ mesh T n (j+1) ≤ T := by
  have h := Finset.mem_range.mp hj
  exact ⟨(mesh_mem hT h.le).1, mesh_strict hT n (Nat.lt_succ_self j), (mesh_mem hT h).2⟩

lemma weight_sum (hT : 0 < T) (hT' : T < 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), weight T n j ≤ -Real.log (1-T) := by
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1),
        (Real.log (1 - mesh T n j) - Real.log (1 - mesh T n (j+1))) := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨_,h₁,h₂⟩ := mesh_order hT hj
      exact ratio_log h₁ (h₂.trans_lt hT')
    _ = _ := by
      rw [Finset.sum_range_sub' (fun j => Real.log (1 - mesh T n j))]
      simp

lemma small_steps (hT : 0 < T) {H : ℝ → ℝ} (hc : ContinuousOn H (Icc 0 T)) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (n+1),
      |H (mesh T n (j+1)) - H (mesh T n j)| ≤ 1 := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) 1 zero_lt_one
  have hd : Tendsto (fun n : ℕ => T / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ =>
      show (n:ℝ) ≤ (n:ℝ)+1 by linarith) tendsto_natCast_atTop_atTop)
  filter_upwards [hd.eventually (gt_mem_nhds hδ)] with n hn j hj
  have hj' := Finset.mem_range.mp hj
  have he : dist (mesh T n (j+1)) (mesh T n j) = T / ((n:ℝ)+1) := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr (mesh_strict hT n (Nat.lt_succ_self j))),
      mesh,mesh,Nat.cast_succ]
    ring
  simpa only [Real.dist_eq] using (h _ (mesh_mem hT hj') _ (mesh_mem hT hj'.le)
    (he.trans_lt hn)).le

lemma eventual_cost (hT : 0 < T) (hT' : T < 1) {H : ℝ → ℝ}
    (hc : ContinuousOn H (Icc 0 T)) (h0 : H 0 = 0) :
    ∀ᶠ n : ℕ in atTop, |defect (H T)| ≤ sumCost T H n := by
  filter_upwards [small_steps hT hc] with n hn
  calc
    _ = |∑ j ∈ Finset.range (n+1),
          (defect (H (mesh T n (j+1))) - defect (H (mesh T n j)))| := by
      rw [Finset.sum_range_sub (fun j => defect (H (mesh T n j)))]
      simp [h0]
    _ ≤ _ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      obtain ⟨_,h₁,h₂⟩ := mesh_order hT hj
      exact defect_le_cost (ratio_pos h₁ (h₂.trans_lt hT'))
        (ratio_le_one h₁ (h₂.trans_lt hT')) (hn j hj)

end Kpz.Profile.Cut.Angle
