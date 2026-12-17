import Kpz.YangianEnergy.Flows
import Kpz.YangianBoundary.Pressure

/-!
# Open spectral rows on a finite chain

A letter joins a distinguished probe to one spin at a prescribed
rapidity. We write lists in matrix product order. The logarithmic
derivative of their product generates a Hermitian linear family of
interactions, and every member preserves the total spin.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic
open scoped ContDiff

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)
    {p : Fin L}

structure Letter (p : Fin L) where
  site : Fin L
  fresh : p ≠ site
  shift : ℝ

abbrev Word (p : Fin L) := List (Letter p)

def gate (a : Letter p) (u : ℝ) : ChainOp d L :=
  pair a.fresh (Q.R (u - a.shift))

def row (l : Word p) (u : ℝ) := (l.map fun a => gate Q a u).prod

lemma row_nil (u : ℝ) : row Q ([] : Word p) u = 1 := rfl

lemma row_cons (a : Letter p) (l : Word p) (u : ℝ) :
    row Q (a::l) u = gate Q a u * row Q l u := by
  rw [row, List.map_cons, List.prod_cons]
  rfl

lemma row_append (l k : Word p) (u : ℝ) :
    row Q (l++k) u = row Q l u * row Q k u := by
  simp only [row, List.map_append, List.prod_append]

lemma smooth_gate (a : Letter p) : Smooth (gate Q a) :=
  smooth_linear ((pair a.fresh).toLinearMap.restrictScalars ℝ)
    (Q.smooth_R.comp (contDiff_id.sub contDiff_const))

lemma smooth_row (l : Word p) : Smooth (row Q l) := by
  induction l with
  | nil => exact contDiff_const
  | cons a l ih =>
    simp_rw [funext (row_cons Q a l)]
    exact (smooth_gate Q a).mul ih

lemma gate_unitary [NeZero d] (a : Letter p) (u : ℝ) :
    (gate Q a u)ᴴ * gate Q a u = 1 ∧ gate Q a u * (gate Q a u)ᴴ = 1 := by
  rw [gate, pair_star, ← map_mul, ← map_mul]
  obtain ⟨h,k⟩ : (Q.R (u-a.shift))ᴴ * Q.R (u-a.shift) = 1 ∧
      Q.R (u-a.shift) * (Q.R (u-a.shift))ᴴ = 1 := Q.labels.unitary _
  rw [h, k, map_one]
  trivial

lemma row_unitary [NeZero d] (l : Word p) (u : ℝ) :
    (row Q l u)ᴴ * row Q l u = 1 ∧ row Q l u * (row Q l u)ᴴ = 1 := by
  induction l with
  | nil => simp [row_nil]
  | cons a l ih =>
    obtain ⟨h,k⟩ := gate_unitary Q a u
    rw [row_cons, conjTranspose_mul, mul_assoc, ← mul_assoc (gate Q a u)ᴴ, h,
      one_mul, ih.1, mul_assoc, ← mul_assoc (row Q l u), ih.2,one_mul,k]
    trivial

lemma gate_spin (a : Letter p) (u : ℝ) (v : Fin N → ℝ) :
    Commute (gate Q a u) (charge (V.act v)) :=
  pair_charge a.fresh ((Q.invariant_R _).act v)

lemma row_spin (l : Word p) (u : ℝ) (v : Fin N → ℝ) :
    Commute (row Q l u) (charge (V.act v)) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons a l ih =>
    rw [row_cons]
    exact (gate_spin Q a u v).mul_left ih

def logarithm (l : Word p) (u : ℝ) := deriv (row Q l) u * (row Q l u)ᴴ

lemma smooth_log (l : Word p) : Smooth (logarithm Q l) :=
  (smooth_deriv (smooth_row Q l)).mul (smooth_star (smooth_row Q l))

lemma log_skew [NeZero d] (l : Word p) (u : ℝ) :
    (logarithm Q l u)ᴴ = -(logarithm Q l u) := by
  have h := ((smooth_diff (smooth_row Q l) u).fun_mul
    (smooth_diff (smooth_star (smooth_row Q l)) u)).deriv
  have hd := iterated_star (smooth_row Q l) 1 u
  rw [iteratedDeriv_one, iteratedDeriv_one] at hd
  rw [show (fun t => row Q l t * (row Q l t)ᴴ) = fun _ => 1 from
      funext fun t => (row_unitary Q l t).2, deriv_const] at h
  erw [hd] at h
  rw [logarithm, conjTranspose_mul, conjTranspose_conjTranspose]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.symm)

def order (l : Word p) (n : ℕ) : ChainOp d L :=
  Complex.I • iteratedDeriv n (logarithm Q l) 0

lemma order_star [NeZero d] (l : Word p) (n : ℕ) : (order Q l n)ᴴ = order Q l n := by
  exact skew_deriv (smooth_log Q l) (log_skew Q l) n

lemma order_spin [NeZero d] (l : Word p) (n : ℕ) (v : Fin N → ℝ) :
    Commute (order Q l n) (charge (V.act v)) := by
  apply Commute.symm
  apply Commute.smul_right
  apply commute_iterated (smooth_log Q l)
  intro t
  have h := commute_iterated (smooth_row Q l) (fun u => (row_spin Q l u v).symm) 1 t
  rw [iteratedDeriv_one] at h
  exact h.mul_right (comm_conjTranspose_of_unitary (row_unitary Q l t).2
    (row_spin Q l t v)).symm

def interaction (l : Word p) : Flows →ₗ[ℝ] ChainOp d L :=
  Finsupp.linearCombination ℝ (order Q l)

lemma interaction_sum (l : Word p) (x : Flows) :
    interaction Q l x = ∑ n ∈ x.support, x n • order Q l n := rfl

lemma interaction_star [NeZero d] (l : Word p) (x : Flows) :
    (interaction Q l x)ᴴ = interaction Q l x := by
  simp only [interaction_sum, conjTranspose_sum, conjTranspose_smul, star_trivial, order_star]

lemma interaction_spin [NeZero d] (l : Word p) (x : Flows) (v : Fin N → ℝ) :
    Commute (interaction Q l x) (charge (V.act v)) := by
  rw [interaction_sum]
  exact Commute.sum_left _ _ _ fun n _ => (order_spin Q l n v).smul_left _

end Kpz.Yangian.BoundaryRow
