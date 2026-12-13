module

public import Quench.FK.Comparison
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Entrywise domination and a quantum operator norm

If the absolute values of matrix entries are bounded by entries of a
nonnegative contraction, apply that contraction to the vector of
coordinate norms. This gives the corresponding operator norm bound
over either real or complex scalars.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Heat

variable {X K : Type*} [Fintype X] [DecidableEq X] [RCLike K]

theorem domination {A : Matrix X X ℝ} {B : Matrix X X K} {L : ℝ}
    (hL : 0 ≤ L) (hA : ∀ z : X → ℝ, (A *ᵥ z) ⬝ᵥ (A *ᵥ z) ≤ z ⬝ᵥ z)
    (hB : ∀ i j, ‖B i j‖ ≤ L * A i j) : ‖B‖ ≤ L := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hL
  intro x
  let z : X → ℝ := fun j => ‖x j‖
  have hi (i : X) : ‖(B *ᵥ x) i‖ ≤ L * (A *ᵥ z) i := by
    simp only [Matrix.mulVec, dotProduct, mul_sum]
    apply le_trans (norm_sum_le _ _)
    exact sum_le_sum fun j _ => by
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB i j) (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ i, (L * (A *ᵥ z) i)^2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) 2
    _ = L^2 * ((A *ᵥ z) ⬝ᵥ (A *ᵥ z)) := by
      simp only [mul_pow, dotProduct, mul_sum]
      exact sum_congr rfl fun i _ => by rw [sq ((A *ᵥ z) i)]
    _ ≤ L^2 * (z ⬝ᵥ z) := mul_le_mul_of_nonneg_left (hA z) (sq_nonneg L)
    _ = _ := by simp only [dotProduct, z, sq]

theorem real_domination {A B : Matrix X X ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hA : ∀ z : X → ℝ, (A *ᵥ z) ⬝ᵥ (A *ᵥ z) ≤ z ⬝ᵥ z)
    (hB : ∀ i j, |B i j| ≤ L * A i j) : ‖B.map Complex.ofReal‖ ≤ L := by
  apply domination hL hA
  intro i j
  simpa using hB i j

end Heat

namespace FK.Mesh

open Potts

variable {I J C : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype C] [DecidableEq C] [Nonempty C] {s : Equiv.Perm J} (Ω : Vacuum s C)
  {ι : I → J} {Y : Matrix (I → C) (I → C) ℝ} {u ε L : ℝ}

/-- The local estimate in a heat sandwich, with the operator norm
on the complex Hilbert space of the quantum ring. -/
theorem heat_bound (hu : 0 < u) (a : Fin 2 → Axis)
    (hY : ∀ (v : Equiv.Perm C) (b c : I → C), Y (v ∘ b) (v ∘ c) = Y b c)
    (hε : 0 < ε) (hL : 0 ≤ L)
    (h : ∀ x y : J → C, ∀ᶠ n in atTop,
      Nonempty ((refineTime s (t := fun _ => u) (fun _ => hu) a n).Comparison ι Y x y ε L)) :
    ‖(Potts.heat (C := C) s Ω.energy u * extend ι Y *
      Potts.heat (C := C) s Ω.energy u).map Complex.ofReal‖ ≤ price C ε * L := by
  exact Heat.real_domination (mul_nonneg (price_nonneg C hε) hL)
    (Ω.heat_contraction (add_nonneg hu.le hu.le))
    (fun x y => heat_entry Ω.energy hu a hY hε hL (h x y))

end FK.Mesh

end Quench
