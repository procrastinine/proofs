module

public import Mbl.Heisenberg.Locality.Hamiltonian
public import Mbl.Heisenberg.Locality.Duhamel
public import Mbl.Heisenberg.Charge

/-!
# Reading the domain wall in the interaction picture

Removing the exchange at the cut leaves the initial wall stationary.
Thus the measurement only probes the relative propagator. A relative
propagator acting on a subinterval can be tested in any larger volume,
since all the additional spins stay in their initial orientations.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator

namespace Locality

variable {Λ Γ : Finset ℤ} {i x : ℤ}

/-- The rank-one projection onto the initial wall configuration. -/
def initial (Λ : Finset ℤ) (x : ℤ) : Op Λ :=
  realDiag fun s => if s = wall Λ x then 1 else 0

private theorem wall_invariant (u v : ↥Λ) (h : u.val ≤ x ↔ v.val ≤ x) :
    swapSites u v (wall Λ x) = wall Λ x := by
  funext i
  change wall Λ x (Equiv.swap u v i) = wall Λ x i
  by_cases hu : i = u
  · subst i
    rw [Equiv.swap_apply_left]
    simp only [wall, h]
  by_cases hv : i = v
  · subst i
    rw [Equiv.swap_apply_right]
    simp only [wall, h]
  rw [Equiv.swap_apply_of_ne_of_ne hu hv]

private theorem swapOp_initial (u v : ↥Λ) (h : u.val ≤ x ↔ v.val ≤ x) :
    Commute (swapOp u v) (initial Λ x) := by
  have he (s : Config Λ) : swapSites u v s = wall Λ x ↔ s = wall Λ x := by
    rw [swapSites_eq_iff, wall_invariant u v h]
  show swapOp u v * initial Λ x = initial Λ x * swapOp u v
  ext s r
  rw [swapOp_mul, mul_swapOp, initial, realDiag, diagonal_apply, diagonal_apply]
  simp only [swapSites_eq_iff u v s r, he]

private theorem exchange_initial (Λ : Finset ℤ) (h : i ≠ x) :
    Commute (exchange Λ i) (initial Λ x) := by
  unfold exchange
  split
  · refine Commute.sub_left ?_ ((Commute.one_left _).smul_left _)
    exact (swapOp_initial _ _ (by dsimp; omega)).smul_left _
  · exact Commute.zero_left _

theorem separated_initial (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) :
    Commute (H Λ W ω - exchange Λ x) (initial Λ x) := by
  have hz (i : ℤ) : Commute (Z Λ i) (initial Λ x) := by
    unfold Z
    split
    · exact diag_commute _ _
    · exact Commute.zero_left _
  apply sub_eq_zero.mp
  rw [sub_mul, mul_sub, sub_sub_sub_comm, H, Finset.sum_mul, Finset.mul_sum,
    ← sum_sub_distrib, sub_eq_zero]
  have he (i : ℤ) :
      (exchange Λ i + ((W * ω i / 2 : ℝ) : ℂ) • Z Λ i) * initial Λ x -
        initial Λ x * (exchange Λ i + ((W * ω i / 2 : ℝ) : ℂ) • Z Λ i) =
      exchange Λ i * initial Λ x - initial Λ x * exchange Λ i := by
    rw [add_mul, mul_add, ((hz i).smul_left _).eq, add_sub_add_right_eq_sub]
  simp_rw [he]
  apply sum_eq_single x
  · intro i _ hi
    exact sub_eq_zero.mpr (exchange_initial Λ hi).eq
  · intro hx
    simp [exchange, hx]

/-- The relative dynamics with the bond at the wall removed. -/
def wallUnitary (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (t : ℝ) : Op Λ :=
  relative (H Λ W ω) (H Λ W ω - exchange Λ x) t

theorem wallUnitary_mem (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (t : ℝ) :
    wallUnitary Λ W ω x t ∈ unitary (Op Λ) :=
  relative_unitary (H_selfAdjoint _ _ _) ((H_selfAdjoint _ _ _).sub (exchange_selfAdjoint _ _)) t

private theorem conjugate_initial (U : Op Λ) (x : ℤ) (s : Config Λ) :
    (U * initial Λ x * star U) s s = (Complex.normSq (U s (wall Λ x)) : ℂ) := by
  rw [Matrix.mul_apply, sum_eq_single (wall Λ x)]
  · simp [initial, realDiag, Matrix.star_apply, Complex.mul_conj]
  · intro i _ hi
    simp [initial, realDiag, hi]
  · simp

theorem wallUnitary_weight (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (t : ℝ)
    (s : Config Λ) :
    Complex.normSq (wallUnitary Λ W ω x t s (wall Λ x)) =
      Complex.normSq (propagator (H Λ W ω) (-t) s (wall Λ x)) := by
  have hc := orbit_eq_of_commute ((H_selfAdjoint Λ W ω).sub (exchange_selfAdjoint Λ x))
    (separated_initial Λ W ω x) t
  have he : wallUnitary Λ W ω x t * initial Λ x * star (wallUnitary Λ W ω x t) =
      propagator (H Λ W ω) (-t) * initial Λ x * star (propagator (H Λ W ω) (-t)) := by
    let A := H Λ W ω
    let B := A - exchange Λ x
    rw [wallUnitary, relative, star_mul, propagator_neg (H_selfAdjoint _ _ _)]
    unfold orbit mixedOrbit at hc
    rw [mul_assoc (star _ * _), ← mul_assoc (initial Λ x), ← mul_assoc _ (initial Λ x * _),
      mul_assoc (star (propagator A t)), ← mul_assoc (propagator B t), hc, mul_assoc]
  apply Complex.ofReal_injective
  rw [← conjugate_initial, ← conjugate_initial, he]

/-- Projection onto configurations with at least `a` down spins on the left. -/
def tailProjection (Λ : Finset ℤ) (x : ℤ) (a : ℝ) : Op Λ :=
  Matrix.diagonal fun s => if a ≤ count Λ x (wall Λ x) - count Λ x s then 1 else 0

theorem tailProjection_norm (Λ : Finset ℤ) (x : ℤ) (a : ℝ) :
    ‖tailProjection Λ x a‖ ≤ 1 := by
  rw [tailProjection, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  split <;> simp

def wallReadout (U : Op Λ) (x : ℤ) (a : ℝ) : ℝ :=
  (star U * (tailProjection Λ x a * U) |>.diag (wall Λ x)).re

theorem wallReadout_eq (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (t a : ℝ) :
    wallReadout (wallUnitary Λ W ω x t) x a = wallTail Λ W ω x t a := by
  rw [wallReadout, diag_apply, Matrix.mul_apply, Complex.re_sum, wallTail]
  refine sum_congr rfl fun s _ => ?_
  rw [tailProjection, Matrix.diagonal_mul, Matrix.star_apply, Complex.star_def]
  split
  · rw [one_mul, mul_comm, Complex.mul_conj, Complex.ofReal_re, wallUnitary_weight]
  · rw [zero_mul, mul_zero, Complex.zero_re]

theorem wallReadout_dist {U V : Op Λ} (hU : U ∈ unitary (Op Λ)) (hV : V ∈ unitary (Op Λ))
    (x : ℤ) (a : ℝ) : |wallReadout U x a - wallReadout V x a| ≤ 2 * ‖U - V‖ := by
  let P := tailProjection Λ x a
  have hp := tailProjection_norm Λ x a
  have he : star U * (P * U) - star V * (P * V) =
      star U * (P * (U-V)) + star (U-V) * (P * V) := by
    rw [star_sub]
    noncomm_ring
  rw [wallReadout, wallReadout, diag_apply, diag_apply, ← Complex.sub_re, ← Matrix.sub_apply]
  refine (Complex.abs_re_le_norm _).trans ((entry_le_opNorm _ _ _).trans ?_)
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU), ← mul_assoc,
    CStarRing.norm_mul_mem_unitary _ hV, two_mul]
  refine add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp))
    ((norm_mul_le _ _).trans ?_)
  rw [norm_star]
  exact mul_le_of_le_one_right (norm_nonneg _) hp

end Locality

end Mbl.Heisenberg
