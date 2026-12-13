module

public import Mbl.Memory.Exact

/-!
# Simultaneous conserved spins on a separated region

Local classical gaps and a small interior transverse field force every
local matrix commuting with the Hamiltonian to be determined by its
diagonal. Transpose symmetry then implies that the whole local commutant
is abelian. In particular the conserved signs obtained for different
spins commute even if the full Hamiltonian has exact degeneracies.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ising

variable {I : Type*} [DecidableEq I] [Fintype I]
    {V : I → ℝ} {D : Bits I → ℝ} {S T : Finset I}
    {A C : Matrix (Bits I) (Bits I) ℂ} {M δ a : ℝ}

theorem Local.mul (hA : Local V S A) (hC : Local V S C) : Local V S (A * C) :=
  local_of_commute (fun _ hi => (hA.commZ hi).mul_left (hC.commZ hi))
    (fun _ hi hv => (hA.commX hi hv).mul_left (hC.commX hi hv))

theorem Local.sub (hA : Local V S A) (hC : Local V S C) : Local V S (A - C) :=
  local_of_commute (fun _ hi => (hA.commZ hi).sub_left (hC.commZ hi))
    (fun _ hi hv => (hA.commX hi hv).sub_left (hC.commX hi hv))

omit [Fintype I] in
theorem Local.transpose (hA : Local V S A) : Local V S Aᵀ where
  support x y h i hi := (hA.support y x h i hi).symm
  fixed i hv hi x y := hA.fixed i hv hi y x

theorem hamiltonian_symm (D : Bits I → ℝ) (V : I → ℝ) :
    (hamiltonian D V).IsSymm :=
  Matrix.IsSymm.add (Matrix.diagonal_transpose _) (field_symm V)

namespace Island

variable (h : Island D V S T M δ a)
include h

/-- A zero-diagonal member of the local commutant must be a fixed point
of a strict contraction, so it vanishes. -/
theorem zero_of_zero_diag (hl : Local V S A) (hc : Commute (hamiltonian D V) A)
    (hd : ∀ x, A x x = 0) : A = 0 := by
  have he : realDiag D * A - A * realDiag D = drive V A := by
    have e := hc.eq
    rw [hamiltonian, add_mul, mul_add] at e
    rw [drive]
    exact sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm _ _))
  have hf : correction D V A = A := by
    ext x y
    rw [correction, Matrix.of_apply, ← he, Matrix.sub_apply, realDiag,
      Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm _ (D y : ℂ), ← sub_mul,
      ← Complex.ofReal_sub]
    by_cases hxy : A x y = 0
    · rw [hxy, mul_zero, zero_div]
    · have hn : x ≠ y := by rintro rfl; exact hxy (hd x)
      have hp := h.positive.trans_le (h.gap x y hn (hl.support x y hxy))
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (abs_pos.mp hp))
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun i => ∑ j, ‖A i j‖)
    Finset.univ_nonempty
  let r := ∑ j, ‖A x j‖
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hrow : Rows A r := fun i => hx i (Finset.mem_univ _)
  have hstep := hl.correction_rows hr hrow h.mass h.positive h.gap h.small x
  rw [hf] at hstep
  have hzero : r ≤ 0 := by
    by_contra! hp
    exact (mul_lt_of_lt_one_left hp h.contraction).not_ge hstep
  ext i j
  exact norm_le_zero_iff.mp ((Finset.single_le_sum (f := fun y => ‖A i y‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans ((hrow i).trans hzero))

theorem eq_of_diag (hl : Local V S A) (hc : Commute (hamiltonian D V) A)
    (hl' : Local V S C) (hc' : Commute (hamiltonian D V) C)
    (hd : ∀ x, A x x = C x x) : A = C := by
  apply sub_eq_zero.mp
  exact h.zero_of_zero_diag (hl.sub hl') (hc.sub_right hc') fun x => sub_eq_zero.mpr (hd x)

theorem symmetric (hl : Local V S A) (hc : Commute (hamiltonian D V) A) : A.IsSymm := by
  have ht : Commute (hamiltonian D V) Aᵀ := by
    have he := congrArg Matrix.transpose hc.eq.symm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, (hamiltonian_symm D V).eq] at he
    exact he
  exact h.eq_of_diag hl.transpose ht hl hc (fun _ => rfl)

/-- The entire local commutant is abelian. There is no assumption on
multiplicities of the full spectrum. -/
theorem abelian (hl : Local V S A) (hc : Commute (hamiltonian D V) A)
    (hl' : Local V S C) (hc' : Commute (hamiltonian D V) C) : Commute A C := by
  have e := (h.symmetric (hl.mul hl') (hc.mul_right hc')).eq
  rw [Matrix.transpose_mul, (h.symmetric hl hc).eq, (h.symmetric hl' hc').eq] at e
  exact e.symm

/-- A simultaneous family of strictly supported, traceless conserved
spins. In particular, the construction does not choose an eigenbasis of
the exterior Hamiltonian. -/
theorem commuting_signs (ha : a < 1 / 2) :
    ∃ R : S → Matrix (Bits I) (Bits I) ℂ,
      (∀ i, (R i).IsHermitian ∧ R i * R i = 1 ∧ trace (R i) = 0 ∧
        Commute (hamiltonian D V) (R i) ∧ Local V S (R i) ∧ Supported T (R i) ∧
        ‖siteZ (i : I) - R i‖ ≤ 2 * (a / (1 - a))) ∧
      ∀ i j, Commute (R i) (R j) := by
  choose R hr using fun i : S => h.exact_sign i.property ha
  refine ⟨R, hr, fun i j => ?_⟩
  obtain ⟨_, _, _, hi, hli, _⟩ := hr i
  obtain ⟨_, _, _, hj, hlj, _⟩ := hr j
  exact h.abelian hli hi hlj hj

end Island

end Ising
end Mbl.Memory
