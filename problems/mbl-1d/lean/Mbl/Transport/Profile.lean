module

public import Mbl.Memory.Dynamics
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Densities and bond currents on a finite open chain

There are n+1 sites and n bonds. The cumulative charge at bond i
counts the sites through i, and the gradient is the left profile
value minus the right one. With these conventions the profile
derivative equals the current of the gradient.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.Transport

open Memory

variable {n : ℕ}

def gradient (f : Fin (n+1) → ℂ) (i : Fin n) := f i.castSucc - f i.succ

/-- An antiderivative with right endpoint value zero. -/
def primitive (u : Fin n → ℂ) (j : Fin (n+1)) :=
  ∑ i, if j ≤ i.castSucc then u i else 0

@[simp] theorem primitive_last (u : Fin n → ℂ) : primitive u (Fin.last n) = 0 := by
  apply sum_eq_zero
  exact fun i _ => ite_eq_right (show ¬ n ≤ i.val from not_le.mpr i.isLt)

@[simp] theorem gradient_primitive (u : Fin n → ℂ) : gradient (primitive u) = u := by
  funext i
  rw [gradient, primitive, primitive, ← sum_sub_distrib, sum_eq_single i]
  · rw [ite_eq_left le_rfl, ite_eq_right (show ¬ i.succ ≤ i.castSucc by change ¬ i.val+1 ≤ i.val; omega), sub_zero]
  · intro j _ hn
    have he : i.castSucc ≤ j.castSucc ↔ i.succ ≤ j.castSucc := by
      change i.val ≤ j.val ↔ i.val + 1 ≤ j.val
      have hne : i.val ≠ j.val := fun h => hn (Fin.ext h.symm)
      omega
    simp only [he, sub_self]
  · simp

section Linear

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

def profile {ι : Type*} [Fintype ι] (q : ι → A) (f : ι → ℂ) := ∑ i, f i • q i

def cumulative (q : Fin (n+1) → A) (i : Fin (n+1)) := ∑ j ∈ Iic i, q j

omit [Module ℂ A] in
lemma cumulative_zero (q : Fin (n+1) → A) : cumulative q 0 = q 0 := by
  have he : Iic (0 : Fin (n+1)) = {0} := by ext i; simp
  rw [cumulative, he, sum_singleton]

omit [Module ℂ A] in
lemma cumulative_last (q : Fin (n+1) → A) : cumulative q (Fin.last n) = ∑ i, q i := by
  have he : Iic (Fin.last n) = univ := by
    ext i
    simp only [mem_Iic, mem_univ, iff_true]
    exact Nat.le_of_lt_succ i.isLt
  rw [cumulative, he]

omit [Module ℂ A] in
lemma cumulative_succ (q : Fin (n+1) → A) (i : Fin n) :
    cumulative q i.succ = cumulative q i.castSucc + q i.succ := by
  have he : Iic i.succ = insert i.succ (Iic i.castSucc) := by
    ext j
    simp only [mem_insert, mem_Iic, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [cumulative, he, sum_insert (by rw [mem_Iic]; change ¬ i.val+1 ≤ i.val; omega), add_comm, cumulative]

theorem telescoping (q : Fin (n+1) → A) (f : Fin (n+1) → ℂ) :
    profile q f = f (Fin.last n) • (∑ i, q i) +
      ∑ i : Fin n, gradient f i • cumulative q i.castSucc := by
  rw [profile, Fin.sum_univ_succ]
  simp only [gradient, sub_smul, sum_sub_distrib]
  rw [show f (Fin.last n) • (∑ i, q i) =
    (∑ i : Fin (n+1), f i • cumulative q i) -
    ∑ i : Fin n, f i.castSucc • cumulative q i.castSucc from by
      rw [Fin.sum_univ_castSucc (fun i => f i • cumulative q i), cumulative_last]; abel]
  rw [Fin.sum_univ_succ, cumulative_zero]
  simp only [cumulative_succ, smul_add, sum_add_distrib]
  abel

end Linear

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

def bondCurrent (H : A) (q : Fin (n+1) → A) (i : Fin n) :=
  Complex.I • (H * cumulative q i.castSucc - cumulative q i.castSucc * H)

def current (H : A) (q : Fin (n+1) → A) (u : Fin n → ℂ) := ∑ i, u i • bondCurrent H q i

private lemma current_sum (H : A) (q : Fin (n+1) → A) (u : Fin n → ℂ) :
    Complex.I • (H * (∑ i, u i • cumulative q i.castSucc) -
      (∑ i, u i • cumulative q i.castSucc) * H) = current H q u := by
  rw [mul_sum, sum_mul, ← sum_sub_distrib, smul_sum]
  apply sum_congr rfl
  intro i hi
  rw [bondCurrent, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm]

theorem current_gradient {H : A} {q : Fin (n+1) → A} (ht : Commute H (∑ i, q i))
    (f : Fin (n+1) → ℂ) :
    Complex.I • (H * profile q f - profile q f * H) = current H q (gradient f) := by
  rw [telescoping, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ht.eq,
    add_sub_add_left_eq_sub, current_sum]

/-- Choosing the zero-endpoint primitive realizes every bond profile
even when the total charge is not conserved. -/
theorem current_primitive (H : A) (q : Fin (n+1) → A) (u : Fin n → ℂ) :
    Complex.I • (H * profile q (primitive u) - profile q (primitive u) * H) =
      current H q u := by
  rw [telescoping, primitive_last, gradient_primitive, zero_smul, zero_add,
    current_sum]

end Algebra

section Dynamics

variable {A : Type*} [CStarAlgebra A] {H : A} {q : Fin (n+1) → A}

theorem profile_derivative (hH : IsSelfAdjoint H) (ht : Commute H (∑ i, q i))
    (f : Fin (n+1) → ℂ) (t : ℝ) :
    HasDerivAt (orbit H (profile q f)) (orbit H (current H q (gradient f)) t) t := by
  rw [← current_gradient ht]
  exact mixedOrbit_hasDerivAt hH H _ t

theorem primitive_derivative (hH : IsSelfAdjoint H) (q : Fin (n+1) → A) (u : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (orbit H (profile q (primitive u))) (orbit H (current H q u) t) t := by
  rw [← current_primitive]
  exact mixedOrbit_hasDerivAt hH H _ t

theorem current_integral (hH : IsSelfAdjoint H) (q : Fin (n+1) → A) (u : Fin n → ℂ)
    (a b : ℝ) :
    (∫ t in a..b, orbit H (current H q u) t) =
      orbit H (profile q (primitive u)) b - orbit H (profile q (primitive u)) a := by
  have hc : Continuous (orbit H (current H q u)) :=
    continuous_iff_continuousAt.mpr (fun t => (mixedOrbit_hasDerivAt hH H _ t).continuousAt)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_derivative hH q u t)
    (hc.intervalIntegrable _ _)

end Dynamics

end Mbl.Transport
