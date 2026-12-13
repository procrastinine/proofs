module

public import Mbl.Probability.JetColumns

/-!
# Derivatives of real spectral projections

For a real Hamiltonian the real parts of the differentiated columns
satisfy the real eigenvalue equation, even when the smooth eigenvectors
are complex. This permits computations in a commutative real algebra.
-/

@[expose] public section
noncomputable section

open Finset Matrix

namespace Mbl.Probability

variable {α I : Type*} [DecidableEq α]

namespace Jet

lemma pair_affine {R V : Type*} [AddCommMonoid R] [AddCommMonoid V]
    (A : Matrix I I R) (C : α → Matrix I I R)
    (f : Matrix I I R → Finset α → V) (hf : ∀ T, f 0 T = 0) (S : Finset α) :
    pair (fun T U => f (affine A C T) U) S = f A S + ∑ i ∈ S, f (C i) (S.erase i) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    have hh : pair (fun T U => f (affine A C (insert i T)) U) S = f (C i) S := by
      rw [← pair_left_zero S (f (C i))]
      refine pair_congr fun T hT U _ => ?_
      rw [affine_insert _ _ (show i ∉ T from fun h => hi (hT h))]
      split <;> simp [hf]
    rw [pair_insert hi, hh, ih (fun M U => f M (insert i U)) (fun _ => hf _),
      sum_insert hi, erase_insert hi, add_left_comm]
    congr 2
    refine sum_congr rfl fun j hj => ?_
    rw [erase_insert_of_ne (by rintro rfl; exact hi hj)]

lemma affine_real (A : Matrix I I ℝ) (C : α → Matrix I I ℝ) (S : Finset α) (i j : I) :
    affine (A.map Complex.ofReal) (fun a => (C a).map Complex.ofReal) S i j =
      Complex.ofReal (affine A C S i j) := by
  rcases eq_empty_or_nonempty S with rfl | ⟨a,ha⟩
  · rfl
  rw [← insert_erase ha, affine_insert _ _ (notMem_erase _ _),
    affine_insert _ _ (notMem_erase _ _)]
  split <;> simp

end Jet

open Jet

namespace JetState

variable [Fintype I] {H : Finset α → Matrix I I ℂ} (p : JetState H)

def realColumn (y : I) (S : Finset α) (i : I) := (p.column y S i).re

lemma real_column_eigen {M : Finset α → Matrix I I ℝ}
    (h : ∀ T i j, H T i j = (M T i j : ℂ)) (y : I) (S : Finset α) :
    pair (fun T U => M T *ᵥ p.realColumn y U) S =
      pair (fun T U => p.energy T • p.realColumn y U) S := by
  funext i
  have hh := congrArg Complex.re (congrFun (congrFun (p.column_eigen y) S) i)
  simpa only [action, scale, pair, realColumn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mulVec, dotProduct, Complex.re_sum, h, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using hh

variable [DecidableEq I]

lemma real_column_complete {v : I → JetState H}
    (hH : ∀ S, (H S).IsHermitian) (he : Function.Injective fun i => (v i).energy ∅)
    (y : I) (S : Finset α) :
    ∑ i, (v i).realColumn y S = if S = ∅ then Pi.single y 1 else 0 := by
  funext j
  have hh := congrArg Complex.re (congrFun (column_complete hH he y S) j)
  by_cases h : S = ∅ <;> by_cases hj : j = y <;>
    simp [h, hj, realColumn, Complex.re_sum, Finset.sum_apply] at hh ⊢ <;> exact hh

lemma column_transition (y : I) (S : Finset α) :
    transition p.vec p.vec (Matrix.single y y 1) S = p.column y S y := by
  have he (v : I → ℂ) : Matrix.single y y 1 *ᵥ v = Pi.single y (v y) := by
    rw [single_mulVec, one_mul]
    rfl
  simp only [transition, column, pair, elem, he, dotProduct_single, Pi.star_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Differentiate once in the y site direction. The remaining
derivatives act on the y,y entry of the projection. -/
lemma energy_column {A : Matrix I I ℂ} {C : α → Matrix I I ℂ}
    (p : JetState (affine A C)) (hA : A.IsHermitian) (hC : ∀ i, (C i).IsHermitian)
    {a : α} {S : Finset α} (ha : a ∉ S) {y : I} (hy : C a = Matrix.single y y 1) :
    p.energy (insert a S) = p.realColumn y S y := by
  have hh := p.affine_hellmann hA hC ha
  rw [hy, p.column_transition] at hh
  exact congrArg Complex.re hh

end JetState

end Mbl.Probability
