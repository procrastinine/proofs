module

public import Quench.Bethe.Chain
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The twisted hopping operator on the half-filled sector
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}

/-- Each unlike pair contributes a diagonal term and an exchange.
At the cut the first bit of the row specifies the direction of the hop. -/
def arrowMatrix (n : ℕ) [NeZero n] {K : Type*} [CommRing K] (d : K) (r : Bit → K) :
    Matrix (Half n) (Half n) K := fun y z =>
  ∑ j, ((if vertical y.1 j = 0 then
      (if y=z then d else 0) + (if odd y.1 j = z.1 then 1 else 0) else 0) +
    (if horizontal y.1 j = 0 then
      (if y=z then d else 0) +
        (if even y.1 j = z.1 then (if j=0 then r (y.1.1 j) else 1) else 0) else 0))

/-- The signed real operator, at twist zero or half a turn. -/
def realB (n : ℕ) [NeZero n] (d : ℝ) (s : Bit) := arrowMatrix n d (fun _ => sign s)

/-- Phase multiplying a hop across the cut, in turns. A down arrow has bit one. -/
def seamPhase (c : ℝ) (b : Bit) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * c * sign b * Complex.I)

/-- The critical arrow operator in the coordinate Bethe equations. -/
def B (n : ℕ) [NeZero n] (γ c : ℝ) := arrowMatrix n (Real.cos γ : ℂ) (seamPhase c)

variable (n : ℕ) [NeZero n]

theorem B_real (γ c : ℝ) (s : Bit) (hs : ∀ b, seamPhase c b = ↑(sign s)) :
    B n γ c = (realB n (Real.cos γ) s).map Complex.ofReal := by
  ext y z
  simp [B,realB,arrowMatrix,hs,apply_ite Complex.ofReal]

theorem B_zero (γ : ℝ) : B n γ 0 = (realB n (Real.cos γ) 0).map Complex.ofReal := by
  exact B_real n γ 0 0 (fun b => by simp [seamPhase])

theorem B_half (γ : ℝ) : B n γ (1/2) = (realB n (Real.cos γ) 1).map Complex.ofReal := by
  apply B_real
  intro b
  rcases bit b with rfl|rfl
  · simp only [seamPhase,sign_zero,sign_one,Complex.ofReal_one,Complex.ofReal_neg,
      Complex.ofReal_div,Complex.ofReal_ofNat]
    rw [show 2 * (Real.pi : ℂ) * (1/2) * 1 * Complex.I = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  simp only [seamPhase,sign_one,Complex.ofReal_one,Complex.ofReal_neg,
      Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [show 2 * (Real.pi : ℂ) * (1/2) * (-1) * Complex.I = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg,Complex.exp_pi_mul_I]
  norm_num

theorem arrowChain_eq (s : Bit) :
    arrowChain n s = (2*(n : ℝ)) • (1 : Matrix (Half n) (Half n) ℝ) -
      (2 : ℝ) • realB n 1 s := by
  ext y z
  have he : (2*(n : ℝ)) * (if y=z then 1 else 0 : ℝ) = ∑ _ : Fin n, 2 * Potts.δ y z := by
    simp [Potts.δ,mul_left_comm,mul_comm]
  rw [arrowChain,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,Matrix.one_apply,he,
    realB,arrowMatrix,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j=0 <;> simp [oddHop,evenHop,Potts.δ,cut,hj,mul_ite,mul_add,sub_sub]

end Quench.Bethe
end
