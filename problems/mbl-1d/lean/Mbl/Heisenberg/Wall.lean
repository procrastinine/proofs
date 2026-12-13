module

public import Mbl.Heisenberg.Weight
public import Mbl.Heisenberg.Pairs
public import Mbl.Heisenberg.Locality.Wall
public import Mbl.Localization.Polarization

/-!
# Overturned spins in the domain wall experiment
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Transport NormedSpace Thermal
open scoped Matrix.Norms.L2Operator
open Filter

variable {Λ : Finset ℤ} {W R ε : ℝ} {ω : ℤ → ℝ} {x : ℤ}

lemma exp_left (Λ : Finset ℤ) (x : ℤ) (s : ℝ) :
    exp (s • left Λ x) = diagonal (fun k => (Real.exp (s * count Λ x k) : ℂ)) := by
  rw [left, realDiag, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext k
  rw [Pi.coe_exp, Pi.smul_apply, Complex.real_smul, ← Complex.exp_eq_exp_ℂ,
    ← Complex.ofReal_mul, Complex.ofReal_exp]

lemma weight_entry (x : ℤ) (A : Op Λ) (i j : Config Λ) :
    Complex.normSq (imag (left Λ x) A (-1/2) i j) =
      Real.exp (count Λ x j - count Λ x i) * Complex.normSq (A i j) := by
  rw [imag,exp_left,exp_left,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_ofReal]
  rw [mul_right_comm _ (Complex.normSq _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- A single tilted column suffices because the wall is a configuration
with all left spins up. This yields a one-sided bound with prefactor one. -/
theorem NearCut.wall (h : NearCut Λ W ω x R ε) (t a u : ℝ)
    (ha : 2 * R + |t| * (Real.exp 1 * ε) ≤ a) :
    wallTail Λ W ω x t (a+u) ≤ Real.exp (-u) := by
  let U := propagator (H Λ W ω) (-t)
  let V := imag (left Λ x) U (-1/2)
  let i := Heisenberg.wall Λ x
  have hm : Real.exp (a+u) * wallTail Λ W ω x t (a+u) ≤ ‖V‖^2 := by
    refine le_trans ?_ (Mbl.Localization.column_mass_le V i)
    rw [wallTail,Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [show Complex.normSq (V j i) = _ from weight_entry x U j i]
    split
    · rename_i he
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (Complex.normSq_nonneg _)
    · rw [mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (a+u))
  refine hm.trans ((pow_le_pow_left₀ (norm_nonneg _) (h.propagator_bound t) 2).trans ?_)
  rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- All finite open chains meeting the cut, and the limiting measurement
on the line, obey the same bound. -/
def WallBound (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (t a : ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u →
    (∀ c d : ℤ, c ≤ x → x+1 ≤ d →
      wallTail (Finset.Icc c d) W ω x t (a+u) ≤ Real.exp (-u)) ∧
    lineWallTail W ω x t (a+u) ≤ Real.exp (-u)

lemma wall_of_near {t a : ℝ}
    (h : ∀ c d : ℤ, x ∈ Finset.Icc c d → NearCut (Finset.Icc c d) W ω x R ε)
    (ha : 2 * R + |t| * (Real.exp 1 * ε) ≤ a) :
    WallBound W ω x t a := by
  intro u _
  constructor
  · exact fun c d hc hd => (h c d (mem_Icc.mpr ⟨hc,by omega⟩)).wall t a u ha
  · apply le_of_tendsto ((wallTail_tendsto W ω x t (a+u)).comp box_tendsto)
    filter_upwards [box_contains {x}] with n hn
    exact (h _ _ (hn (mem_singleton_self x))).wall t a u ha

end Mbl.Heisenberg
