module

public import Mbl.Counting.MultipleCuts
public import Mbl.Localization.Entanglement.Approximation

/-!
# Fidelity with a state of bounded Schmidt rank

In coefficient matrices the overlap is the Hilbert–Schmidt pairing.
Taking the optimal scalar multiple of a proposed approximant converts
a lower bound on the rank needed for approximation into a bound on
squared overlap. The same cut works against all approximants.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.MultipleCuts

open Matrix Finset Real Mbl.Localization.Entanglement
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

omit [DecidableEq L] [DecidableEq R] in
private theorem subtract_projection (X Y : Matrix L R ℂ) :
    let c := (Xᴴ*Y).trace
    frobSq (Y - c • X) = frobSq Y + ‖c‖^2*frobSq X - 2*‖c‖^2 := by
  let c := (Xᴴ*Y).trace
  have ha : ((c • X)ᴴ * Y).trace.re = ‖c‖^2 := by
    rw [conjTranspose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.star_def,
      Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  have hb : (Yᴴ * (c • X)).trace.re = ‖c‖^2 := by
    rw [← ha, ← Complex.conj_re ((Yᴴ * (c • X)).trace),← Complex.star_def,← trace_conjTranspose,
      conjTranspose_mul,conjTranspose_conjTranspose]
  change frobSq (Y - c • X) = frobSq Y + ‖c‖^2*frobSq X - 2*‖c‖^2
  rw [← frobSq_smul,frobSq_eq,frobSq_eq Y,frobSq_eq (c • X)]
  simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re,ha,hb]
  ring

/-- A Schmidt-rank bound times the largest squared Schmidt coefficient
bounds the squared overlap with any normalized approximant. -/
theorem overlap (X Y : Matrix L R ℂ) (hx : frobSq X ≤ 1) :
    ‖(Xᴴ * Y).trace‖^2 ≤ X.rank * ‖Y‖^2 := by
  by_cases hc : (Xᴴ*Y).trace = 0
  · rw [hc,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have h := rank_error ((Xᴴ*Y).trace • X) Y
  rw [subtract_projection,rank_smul_of_mem_nonZeroDivisors X
    (mem_nonZeroDivisors_iff_ne_zero.mpr hc)] at h
  linarith only [h,mul_le_of_le_one_right (sq_nonneg ‖(Xᴴ*Y).trace‖) hx]

/-- Arbitrary reshapes can be used for different cuts. At one selected
cut the estimate holds simultaneously against every matrix X whose
Schmidt rank is at most D, even when X depends on the vector. -/
theorem best_overlap {α ι : Type*} [Fintype ι] {s : Finset α}
    {P Q : α → Type*} [∀ j, Fintype (P j)] [∀ j, Fintype (Q j)]
    [∀ j, DecidableEq (P j)] [∀ j, DecidableEq (Q j)]
    (Y : ∀ j, ι → Matrix (P j) (Q j) ℂ) {i : ι} {a δ C : ℝ}
    (hs : s.Nonempty) (ha : 0 < a) (hC : 0 ≤ C)
    (hi : i ∉ exceptions s (fun j k => ‖Y j k‖^2) (C*a^(-δ))) :
    ∃ j ∈ s, ∀ (D : ℕ) (X : Matrix (P j) (Q j) ℂ), frobSq X ≤ 1 → X.rank ≤ D →
      ‖(Xᴴ * Y j i).trace‖^2 ≤ D * (√C*a^(-(δ/2))) := by
  obtain ⟨j,hj,h⟩ := best_cut hs ha hC hi
  refine ⟨j,hj,fun D X hx hd => (overlap X (Y j i) hx).trans ?_⟩
  exact mul_le_mul (Nat.cast_le.mpr hd) h (sq_nonneg _) (Nat.cast_nonneg _)

end Mbl.Counting.MultipleCuts
