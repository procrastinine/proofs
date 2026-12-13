module

public import Mbl.Heisenberg.Locality.Limit
public import Mbl.Heisenberg.Locality.Truncation
public import Mbl.Heisenberg.Locality.WallEmbedding

/-!
# The infinite-line domain wall measurement

The difference between the two relative propagators is controlled by
the evolution of just one exchange term. The error in the resulting
probability is uniform over the threshold, the volume containing the
truncation interval and all realizations of the field.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator

open Filter Locality
open scoped Topology

namespace Locality

theorem wallUnitary_truncate (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (n : ℕ)
    {Γ : Finset ℤ} (k : window x (x+1) n ⊆ Γ) (t : ℝ) :
    ‖wallUnitary Γ W ω x t - embed k (wallUnitary (window x (x+1) n) W ω x t)‖ ≤
      (2 * (1/2 : ℝ)^n) * Real.exp (8 * |t|) := by
  let Λ := window x (x+1) n
  let S : Finset ℤ := {x,x+1}
  have hs : S ⊆ Icc x (x+1) := by
    intro i hi
    rw [mem_Icc]
    simp only [S, mem_insert, mem_singleton] at hi
    omega
  have h : S ⊆ Λ := hs.trans (subset_window _ _ _)
  have h₀ : x ∈ S := by simp [S]
  have h₁ : x+1 ∈ S := by simp [S]
  have he : embed k (wallUnitary Λ W ω x t) =
      relative (embed k (H Λ W ω)) (embed k (H Λ W ω) - embed k (exchange Λ x)) t := by
    simp only [wallUnitary, relative, map_mul, map_star, embed_propagator, map_sub]
  rw [he]
  unfold wallUnitary
  refine compare_relative (H_selfAdjoint _ _ _) ((H_selfAdjoint _ _ _).map _)
    (exchange_selfAdjoint _ _) ((exchange_selfAdjoint _ _).map _) (by positivity) ?_ t
  intro u
  have hu := truncate_orbit hs W ω (exchange S x) n h k (inter_eq_right.mpr k).symm u
  rw [embed_exchange _ h₀ h₁, embed_exchange _ h₀ h₁, embed_orbit] at hu
  refine hu.trans ?_
  rw [← mul_assoc 8 2]
  gcongr <;> linarith [exchange_norm_le S x]

end Locality

theorem wallTail_local (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (a : ℝ) :
    LocalApprox (fun Γ t => wallTail Γ W ω x t a) (window x (x+1)) 4 := by
  intro n Γ hΓ t
  dsimp only
  rw [← wallReadout_eq, ← wallReadout_eq, ← wallReadout_embed hΓ]
  have hu : embed hΓ (wallUnitary (window x (x+1) n) W ω x t) ∈ unitary (Op Γ) := by
    rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul]
    have hh := Unitary.mem_iff.mp (wallUnitary_mem (window x (x+1) n) W ω x t)
    rw [hh.1, hh.2, map_one]
    exact ⟨rfl,rfl⟩
  refine (wallReadout_dist (wallUnitary_mem _ _ _ _ _) hu x a).trans ?_
  refine (mul_le_mul_of_nonneg_left (wallUnitary_truncate W ω x n hΓ t)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

/-- The wall tail probabilities have a common limit along all
exhaustions by finite sets of sites. -/
theorem wallTail_tendsto (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (t a : ℝ) :
    Tendsto (fun Γ => wallTail Γ W ω x t a) atTop (𝓝 (lineWallTail W ω x t a)) :=
  (wallTail_local W ω x a).tendsto t

theorem wallTail_error (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (t a : ℝ) (n : ℕ)
    {Γ : Finset ℤ} (hΓ : Icc (x-n) (x+1+n) ⊆ Γ) :
    |wallTail Γ W ω x t a - lineWallTail W ω x t a| ≤
      8 * Real.exp (8 * |t|) * (1/2 : ℝ)^n := by
  have h := (wallTail_local W ω x a).error n Γ hΓ t
  norm_num at h
  exact h

end Mbl.Heisenberg
