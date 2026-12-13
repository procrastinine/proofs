module

public import Quench.FK.EnergyOperators

/-!
# Two local changes of wiring

The four partition functions obtained by opening or closing two
distinguished wires have a nonnegative determinant. Two different
measurements at these wires change the determinant by precisely one
scalar factor per measurement.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts Matrix

variable {V E C : Type*}

structure Coeff where
  constant : ℝ
  equal : ℝ

def Coeff.det (v w : Coeff) := v.constant * w.equal - v.equal * w.constant

def Coeff.pair (v w : Coeff) (Z A B D : ℝ) :=
  v.constant * (w.constant * Z + w.equal * B) + v.equal * (w.constant * A + w.equal * D)

theorem Coeff.determinant (u v w x : Coeff) (Z A B D : ℝ) :
    v.pair x Z A B D * u.pair w Z A B D - v.pair w Z A B D * u.pair x Z A B D =
      u.det v * w.det x * (Z * D - A * B) := by
  unfold det pair
  ring

def Coeff.test [DecidableEq C] (v : Coeff) (a : V × V) (c : V → C) :=
  v.constant + v.equal * δ (c a.1) (c a.2)

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E)

def determinant (a b : V × V) :=
  P.Z r T * P.Z (r ⊔ wire a ⊔ wire b) T - P.Z (r ⊔ wire a) T * P.Z (r ⊔ wire b) T

theorem determinant_formula [Finite V] (a b : V × V) :
    P.q * P.determinant r T a b =
      P.Z r T * P.Z (r ⊔ wire a) T * (P.q - 1) *
        (P.prob (r ⊔ wire a) T b - P.prob r T b) := by
  rw [determinant, mul_sub, mul_left_comm P.q (P.Z r T),
    mul_left_comm P.q (P.Z (r ⊔ wire a) T), merge_partition, merge_partition, factor, factor]
  ring

theorem determinant_nonneg [Finite V] (a b : V × V) : 0 ≤ P.determinant r T a b := by
  apply nonneg_of_mul_nonneg_right _ P.q_pos
  rw [P.determinant_formula]
  exact mul_nonneg (mul_nonneg (mul_nonneg (P.Z_pos _ _).le (P.Z_pos _ _).le)
    P.qm_nonneg) (sub_nonneg.mpr ((same P).probability T le_sup_left b))

variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

theorem linear_insert (a : V × V) (u : Coeff) (f : (V → C) → ℝ) :
    P.spinTotal r T (fun c => u.test a c * f c) =
      u.constant * P.spinTotal r T f + u.equal * P.spinTotal (r ⊔ wire a) T f := by
  have he : (fun c => u.test a c * f c) =
      (fun c => u.constant * f c - (-u.equal) * (δ (c a.1) (c a.2) * f c)) := by
    funext c
    unfold Coeff.test
    ring
  rw [he, spin_sum_sub, spin_sum_mul, spin_sum_mul, neg_mul, sub_neg_eq_add, impose_pair]

theorem pair_insert (hq : P.q = Potts.q C) (a b : V × V) (u v : Coeff) :
    P.spinTotal r T (fun c : V → C => u.test a c * v.test b c) =
      u.pair v (P.Z r T) (P.Z (r ⊔ wire a) T) (P.Z (r ⊔ wire b) T)
        (P.Z (r ⊔ wire a ⊔ wire b) T) := by
  have h (s : Setoid V) := P.linear_insert s T b v (fun _ : V → C => 1)
  simp only [mul_one, P.spin_partition _ _ hq] at h
  rw [P.linear_insert, h, h, Coeff.pair]

end Model

end Quench.FK
