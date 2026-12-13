module

public import Quench.FK.NetworkPaths
public import Quench.Matrices.HeatOrder

/-!
# Ordering the couplings of two Potts Hamiltonians

Increasing exchange and decreasing transverse fields makes the old
Hamiltonian minus the new one a positively oriented observable.
The two imaginary-time kernels have a strictly positive mixed trace
even if some fields vanish or the spatial graph is disconnected.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Network

open Matrix Potts NormedSpace

variable {J E C : Type*}

structure Stronger (A B : Network J E) : Prop where
  topology : A.ends = B.ends
  exchange : ∀ e, B.exchange e ≤ A.exchange e
  field : ∀ j, A.field j ≤ B.field j

variable [Fintype J] [DecidableEq J] [Fintype E] [Fintype C] [DecidableEq C]
  {A B : Network J E}

theorem Stronger.oriented (h : Stronger A B) : Oriented (B.H C - A.H C) := by
  rw [H, H, neg_sub_neg, add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib, h.topology]
  apply Oriented.add
  · apply Oriented.sum
    intro e _
    rw [← sub_smul]
    exact Oriented.smul (sub_nonneg.mpr (h.exchange e)) (.exchange _)
  · apply Oriented.sum
    intro j _
    rw [← sub_smul, ← neg_sub, neg_smul, ← smul_neg]
    exact Oriented.smul (sub_nonneg.mpr (h.field j)) (.opposite _)

variable (A B)

theorem raw_nonneg (a b : J → C) : 0 ≤ A.raw C a b := by
  rw [A.raw_apply]
  refine add_nonneg (sum_nonneg (fun j _ => ?_)) (mul_nonneg (δ_nonneg _ _)
    (sum_nonneg fun e _ => ?_))
  · exact mul_nonneg (A.field_nonneg j) (prod_nonneg fun _ _ => δ_nonneg _ _)
  · exact mul_nonneg (A.exchange_nonneg e) (mul_nonneg (Nat.cast_nonneg _) (δ_nonneg _ _))

theorem heat_zero (a : ℝ) : A.heat C a 0 = 1 := by
  rw [heat, zero_smul, NormedSpace.exp_zero]

theorem heat_add (a t u : ℝ) : A.heat C a (t+u) = A.heat C a t * A.heat C a u := by
  unfold heat
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_right u).smul_left t)]

variable [Nonempty C]

theorem heat_nonneg (a : ℝ) {u : ℝ} (hu : 0 ≤ u) (i j : J → C) : 0 ≤ A.heat C a u i j := by
  rw [A.heat_eq, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (Heat.exp_nonneg A.raw_nonneg hu _ _)

theorem heat_diagonal (a : ℝ) {u : ℝ} (hu : 0 ≤ u) (i : J → C) : 0 < A.heat C a u i i := by
  rw [A.heat_eq, Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (Real.exp_pos _) (one_pos.trans_le (Heat.exp_diagonal A.raw_nonneg hu _))

theorem mixed_trace_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℝ) :
    0 < trace (A.heat C a u * B.heat C b v) :=
  Heat.trace_pair_pos (A.heat_nonneg a hu) (B.heat_nonneg b hv)
    (A.heat_diagonal a hu) (B.heat_diagonal b hv)

theorem trace_pos {u : ℝ} (hu : 0 ≤ u) (a : ℝ) : 0 < trace (A.heat C a u) :=
  sum_pos (fun i _ => A.heat_diagonal a hu i) univ_nonempty

end Quench.FK.Network
