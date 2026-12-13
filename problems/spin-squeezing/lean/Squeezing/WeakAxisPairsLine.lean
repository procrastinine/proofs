module

public import Squeezing.WeakAxisPairs

@[expose] public section

/-!
# Total variation on one side of a fixed site

For a function on a finite ordered path, two values on the same side
of a marked site can be compared using only edges that avoid it. The
discrete fundamental theorem below allows either order of the endpoints.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}
variable {r : ℕ} {t : ℝ}
namespace Line


def upto (f : Fin (r+1) → ℝ) (x : Fin (r+1)) (e : Fin r) :=
  if e.val < x.val then f e.succ - f e.castSucc else 0

theorem telescope (f : Fin (r+1) → ℝ) (x : Fin (r+1)) :
    ∑ e, upto f x e = f x - f 0 := by
  induction x using Fin.induction with
  | zero => simp [upto]
  | succ j ih =>
    have hh (e : Fin r) : upto f j.succ e = upto f j.castSucc e +
        if e=j then f j.succ-f j.castSucc else 0 := by
      by_cases he : e = j
      · subst e
        simp [upto]
      simp only [upto,Fin.val_succ,Fin.val_castSucc,ite_eq_right he,add_zero]
      have h : e.val < j.val+1 ↔ e.val < j.val := by omega
      rw [if_congr h rfl rfl]
    simp only [hh,sum_add_distrib,ih,sum_ite_eq',mem_univ,ite_true]
    ring

def side (m x y : Fin (r+1)) := x < m ∧ y < m ∨ m < x ∧ m < y

theorem upto_bound {m x y : Fin (r+1)} (hs : side m x y)
    (f : Fin (r+1) → ℝ) (e : Fin r) (p : ℝ) (hp : 0 ≤ p)
    (he : m ≠ e.castSucc → m ≠ e.succ → |f e.castSucc - f e.succ| ≤ p) :
    upto f x e - upto f y e ≤ p := by
  unfold side at hs
  rw [upto,upto]
  have hh : (e.val < x.val ∧ ¬e.val < y.val) ∨ (¬e.val < x.val ∧ e.val < y.val) →
      |f e.castSucc-f e.succ| ≤ p := by
    intro hz
    exact he (fun h => by subst m; simp only [Fin.lt_def,Fin.val_castSucc] at hs; omega)
      (fun h => by subst m; simp only [Fin.lt_def,Fin.val_succ] at hs; omega)
  split_ifs with hx hy hy
  · simpa only [sub_self] using hp
  · rw [sub_zero,←neg_sub]
    exact (neg_le_abs _).trans (hh (Or.inl ⟨hx,hy⟩))
  · rw [zero_sub,neg_sub]
    exact (le_abs_self _).trans (hh (Or.inr ⟨hx,hy⟩))
  · simpa only [sub_self] using hp

theorem variation {m x y : Fin (r+1)} (hs : side m x y)
    (f : Fin (r+1) → ℝ) (p : Fin r → ℝ) (hp : ∀ e, 0 ≤ p e)
    (he : ∀ e : Fin r, m ≠ e.castSucc → m ≠ e.succ → |f e.castSucc-f e.succ| ≤ p e) :
    f x ≤ f y + ∑ e, p e := by
  have ht := sum_le_sum (s := univ) fun e _ => upto_bound hs f e _ (hp e) (he e)
  rw [sum_sub_distrib,telescope,telescope] at ht
  linarith only [ht]


theorem edge_cost {x y d : ℝ} (ht : 0 < t) (hd : |x-y| ≤ 2*d) :
    |x^2-y^2| ≤ (x^2+y^2)/(2*t)+4*t*d^2 := by
  rw [sq_sub_sq,abs_mul]
  refine (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans ?_
  apply (mul_le_mul_iff_right₀ ht).mp
  have he : t*((x^2+y^2)/(2*t)+4*t*d^2) = (x^2+y^2)/2+4*t^2*d^2 := by
    field_simp
  rw [he]
  have hu := sq_nonneg (|x+y| - 4*t*d)
  nlinarith only [hu,sq_abs (x+y),sq_nonneg (x-y)]

theorem value_bound (f : Fin (r+1) → ℝ) (d : Fin r → ℝ)
    {m x y : Fin (r+1)} (hs : side m x y) (ht : 0 < t)
    (he : ∀ e : Fin r, m ≠ e.castSucc → m ≠ e.succ →
      |f e.castSucc-f e.succ| ≤ 2*d e) :
    f x^2 ≤ f y^2 + (∑ i, f i^2)/t + 4*t*∑ e, d e^2 := by
  let cost (e : Fin r) := (f e.castSucc^2+f e.succ^2)/(2*t)+4*t*d e^2
  have hp (e : Fin r) : 0 ≤ cost e := by unfold cost; positivity
  have hx := variation hs (fun i => f i^2) cost hp
    (fun e h₁ h₂ => edge_cost ht (he e h₁ h₂))
  have hl : (∑ e : Fin r, f e.castSucc^2) ≤ ∑ i, f i^2 := by
    rw [Fin.sum_univ_castSucc (fun i => f i^2)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hr : (∑ e : Fin r, f e.succ^2) ≤ ∑ i, f i^2 := by
    rw [Fin.sum_univ_succ (fun i => f i^2)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hc : ∑ e, cost e ≤ (∑ i, f i^2)/t + 4*t*∑ e, d e^2 := by
    unfold cost
    rw [sum_add_distrib,←sum_div,sum_add_distrib,←mul_sum]
    refine add_le_add ?_ le_rfl
    apply (div_le_iff₀ (by positivity : 0 < 2*t)).mpr
    rw [show ((∑ i, f i^2)/t)*(2*t) = 2*∑ i, f i^2 by field_simp]
    linarith only [hl,hr]
  linarith only [hx,hc]


variable (q : Fin (r+1) ≃ Fin N) (F : Fin N → Fin N → ℝ) (E : Fin N → Fin r → ℝ)

structure Estimate : Prop where
  symmetric : ∀ i j, F i j = F j i
  shift : ∀ i, ∀ e : Fin r, i ≠ q e.castSucc → i ≠ q e.succ →
    |F i (q e.castSucc) - F i (q e.succ)| ≤ 2*E i e

def paid (t : ℝ) (i : Fin N) := (∑ j, F i j^2)/t + 4*t*∑ e, E i e^2

theorem paid_nn (ht : 0 < t) (i : Fin N) : 0 ≤ paid F E t i := by unfold paid; positivity

variable {q F E}

theorem compare (h : Estimate q F E) (ht : 0 < t)
    (hs : side (q.symm i) (q.symm j) (q.symm k)) :
    F i j ^ 2 ≤ F i k ^ 2 + paid F E t i := by
  have he (e : Fin r) (h₁ : q.symm i ≠ e.castSucc) (h₂ : q.symm i ≠ e.succ) :
      |F i (q e.castSucc) - F i (q e.succ)| ≤ 2 * E i e :=
    h.shift i e (fun hx => h₁ (by rw [hx,Equiv.symm_apply_apply]))
      (fun hx => h₂ (by rw [hx,Equiv.symm_apply_apply]))
  have hh := value_bound (fun x => F i (q x)) (E i) hs ht he
  simpa only [Equiv.apply_symm_apply,Equiv.sum_comp q (fun j => F i j^2),
    paid,add_assoc] using hh

theorem compare_pair (h : Estimate q F E) (ht : 0 < t)
    (hn : i ≠ j) (k : Fin N) :
    F i j ^ 2 ≤ F i k ^ 2 + F j k ^ 2 + (paid F E t i + paid F E t j) := by
  have hs : side (q.symm i) (q.symm j) (q.symm k) ∨
      side (q.symm j) (q.symm i) (q.symm k) := by
    have hne := q.symm.injective.ne hn
    unfold side
    omega
  rcases hs with hx | hx
  · linarith only [compare h ht hx,paid_nn F E ht j,sq_nonneg (F j k)]
  rw [h.symmetric i j]
  linarith only [compare h ht hx,paid_nn F E ht i,sq_nonneg (F i k)]

end Line
end Pairs
end Squeezing.WeakAxis
