module

public import Quench.Potts.Analytic.UnitaryCell
public import Quench.Potts.Rectangles.ProjectedTrace

/-!
# Unitary propagation along the row

The physical colours are summed one at a time. In the auxiliary variable
the same projection is left after each summation, even when the number of
sites is large.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Inversion

open Matrix
open scoped Matrix.Norms.L2Operator

variable {C : Type*} [Fintype C] [DecidableEq C] {u r : ℂ} {n : ℕ}

def P (C : Type*) [Fintype C] [DecidableEq C] : Matrix C C ℂ :=
  Matrix.of fun i j => meanZero i j

theorem P_mul (a b : C) : P C * projected u r a b = projected u r a b := by
  ext j k
  simp only [Matrix.mul_apply, P, of_apply, meanZero, sub_mul, sum_sub_distrib,
    ← mul_sum, projected_col, mul_zero, sub_zero]
  simp [ite_mul]

theorem mul_P (a b : C) : projected u r a b * P C = projected u r a b := by
  ext j k
  simp only [Matrix.mul_apply, P, of_apply, meanZero, mul_sub, sum_sub_distrib,
    ← sum_mul, projected_row, zero_mul, sub_zero]
  simp [mul_ite]

theorem Boundary.gram [Nonempty C] (h : Boundary C u r) (b c : C) :
    (∑ a, (projected u r a b)ᴴ * projected u r a c) = if b = c then P C else 0 := by
  ext j k
  have e := congrArg (fun M : Matrix (C × C) (C × C) ℂ => M (b,j) (c,k)) h.unitary
  by_cases hbc : b = c <;>
    simpa [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, cell, P, hbc] using e

def chain (u r : ℂ) (a b : Fin n → C) : Matrix C C ℂ :=
  ringProduct fun i => projected u r (a i) (b i)

theorem chain_cons (a b : Fin (n+1) → C) :
    chain u r a b = projected u r (a 0) (b 0) * chain u r (a ∘ Fin.succ) (b ∘ Fin.succ) :=
  ringProduct_succ _

theorem P_chain (hn : 0 < n) (a b : Fin n → C) : P C * chain u r a b = chain u r a b := by
  cases n with
  | zero => omega
  | succ n => rw [chain_cons, ← Matrix.mul_assoc, P_mul]

theorem chain_P (hn : 0 < n) (a b : Fin n → C) : chain u r a b * P C = chain u r a b := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [chain_cons, Matrix.mul_assoc]
    cases n with
    | zero => simp [chain, ringProduct, mul_P]
    | succ n => rw [ih (by omega)]

omit [Fintype C] [DecidableEq C] in
private theorem words_eq {b c : Fin (n+1) → C} :
    b = c ↔ b 0 = c 0 ∧ b ∘ Fin.succ = c ∘ Fin.succ := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₀,h'⟩
    funext j
    exact Fin.cases h₀ (fun i => congrFun h' i) j

theorem Boundary.propagate [Nonempty C] (h : Boundary C u r) (b c : Fin n → C) :
    (∑ a, (chain u r a b)ᴴ * P C * chain u r a c) = if b = c then P C else 0 := by
  induction n with
  | zero =>
    have he : b = c := Subsingleton.elim _ _
    simp [chain, ringProduct, he]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => C)), Fintype.sum_prod_type,
      sum_comm]
    have hf (d : Fin n → C) :
        ∑ x : C, (chain u r (Fin.consEquiv _ (x,d)) b)ᴴ * P C *
            chain u r (Fin.consEquiv _ (x,d)) c =
          (chain u r d (b ∘ Fin.succ))ᴴ *
            (if b 0 = c 0 then P C else 0) * chain u r d (c ∘ Fin.succ) := by
      rw [← h.gram, Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun x _ => ?_
      simp only [chain_cons, Fin.consEquiv_apply, Fin.cons_zero,
        show (@Fin.cons n (fun _ => C) x d) ∘ Fin.succ = d from funext fun i => Fin.cons_succ _ _ i,
        conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P C), P_mul]
    simp only [hf]
    by_cases h₀ : b 0 = c 0
    · rw [ite_eq_left h₀, ih]
      simp only [words_eq (b := b) (c := c), h₀, true_and]
    · simp [h₀, show b ≠ c by rintro rfl; contradiction]


abbrev Word (C : Type*) (n : ℕ) := Fin n → C

/-- The unsummed auxiliary index has the same size for every length. -/
def joined (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (u r : ℂ) :
    Matrix (Word C n × C) (Word C n × C) ℂ :=
  Matrix.of fun a b => chain u r a.1 b.1 a.2 b.2

theorem Boundary.product [Nonempty C] (h : Boundary C u r) (hn : 0 < n) :
    (joined C n u r)ᴴ * joined C n u r =
      Matrix.of fun b c => if b.1 = c.1 then (meanZero b.2 c.2 : ℂ) else 0 := by
  ext ⟨b,j⟩ ⟨c,k⟩
  have he := h.propagate b c
  simp only [Matrix.mul_assoc, P_chain hn] at he
  have e := congrArg (fun M : Matrix C C ℂ => M j k) he
  by_cases hbc : b = c <;>
    simpa [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, joined, P, hbc] using e

theorem Boundary.norm_product [Nonempty C] (h : Boundary C u r) (hn : 0 < n) :
    ‖joined C n u r‖ ≤ 1 :=
  block_norm _ (h.product hn)
end Quench.Potts.Inversion
end
