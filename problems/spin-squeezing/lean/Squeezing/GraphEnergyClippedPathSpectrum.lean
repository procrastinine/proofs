module

public import Squeezing.GraphEnergyClippedPath

@[expose] public section

/-!
# Singular modes of the path incidence matrix

Diagonalizing in the edge space avoids an exceptional zero mode. The
prefix sum is a right inverse of incidence, which will give a direct
inverse trace estimate.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open scoped ComplexConjugate InnerProductSpace

namespace Path
variable {N r : ℕ} {v : Space N} {i j : Fin N} {y z : ℝ}


open Matrix Unitary

def gradient (r : ℕ) : Matrix (Fin r) (Fin (r+1)) ℝ :=
  Matrix.of fun e i => (if i = e.castSucc then 1 else 0) - (if i = e.succ then 1 else 0)

def step (e : Fin r) (i : Fin (r+1)) : ℝ := if i.val ≤ e.val then 1 else 0

theorem gradient_apply (e : Fin r) (w : Fin (r+1) → ℝ) :
    ∑ i, gradient r e i * w i = w e.castSucc - w e.succ := by
  simp [gradient,sub_mul,sum_sub_distrib]

theorem step_diff (e f : Fin r) :
    step e f.castSucc - step e f.succ = if f = e then 1 else 0 := by
  unfold step
  by_cases he : f = e
  · subst f; simp
  rw [ite_eq_right he,Fin.val_castSucc,Fin.val_succ]
  by_cases h : f.val ≤ e.val
  · rw [ite_eq_left h,ite_eq_left (show f.val + 1 ≤ e.val by omega)]
    ring
  rw [ite_eq_right h,ite_eq_right (show ¬f.val + 1 ≤ e.val by omega)]
  ring

structure Spectrum (r : ℕ) where
  b : Fin r → Fin r → ℝ
  a : Fin r → Fin (r+1) → ℝ
  rate : Fin r → ℝ
  basis : ∀ k l, ∑ e, b k e*b l e = if k = l then 1 else 0
  basis' : ∀ e, ∑ k, b k e^2 = 1
  grad : ∀ k e, a k e.castSucc - a k e.succ = b k e * rate k
  lift : ∀ k i, a k i = ∑ e, b k e * gradient r e i

theorem spectrum_exists (r : ℕ) : Nonempty (Spectrum r) := by
  let D := gradient r
  obtain ⟨U,d,h⟩ := spectral_exists (Matrix.isSymm_mul_transpose_self D)
  let B : Mat r := U.val
  have h₁ : B.transpose * B = 1 := by
    simpa only [B,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using U.property.1
  have h₂ : B * B.transpose = 1 := by
    simpa only [B,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using U.property.2
  have he : D * (D.transpose * B) = B * Matrix.diagonal d := by
    rw [← Matrix.mul_assoc,h,spectral,conjStarAlgAut_apply,Matrix.mul_assoc,
      show star (U.val) * B = 1 from U.property.1,Matrix.mul_one]
  refine ⟨⟨fun k e => B e k,fun k i => (D.transpose * B) i k,d,?_,?_,?_,?_⟩⟩
  · intro k l
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using
      congrArg (fun A : Mat r => A k l) h₁
  · intro e
    simpa only [sq,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] using
      congrArg (fun A : Mat r => A e e) h₂
  · intro k e
    rw [← gradient_apply e (fun i => (D.transpose * B) i k)]
    have h' := (congrArg (fun A : Mat r => A e k) he).trans (Matrix.mul_diagonal d B e k)
    change (D * (D.transpose * B)) e k = B e k * d k at h'
    rw [Matrix.mul_apply] at h'
    exact h'
  · intro k i
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun e _ => mul_comm _ _

end Path

end Squeezing.GraphEnergy.Clipped
