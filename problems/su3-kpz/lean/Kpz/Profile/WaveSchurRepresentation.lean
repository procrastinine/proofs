module

public import Kpz.Profile.WaveSchurRank

/-!
# The exact circle representation for the canonical Schur solution
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.ComplexKernel

open UniformColour.Certificate.Square.Circle
open HalfLine Axis

attribute [local instance] nontrivial_space
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {b : ℝ → ℕ → ℝ} {L : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L)


include h hL

lemma brackets : bracket (involution b L) (motion b 0) =
    bracket (signOp + integral (correction h hL)) (motion b 0) := by
  let A := bracket (involution b L) (motion b 0)
  let B := bracket (signOp + integral (correction h hL)) (motion b 0)
  have he : A * W b L = B * W b L := by
    apply ext_basis
    intro i
    rw [mul_apply_eq_comp,mul_apply_eq_comp]
    rcases basis_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · change bracket (involution b L) (motion b 0) (pos b L n) = B (pos b L n)
      rw [comm_pos h hL]
      exact ((hasSum_ite_eq n ((2*b L (n+1)) • neg b L n)).congr_fun
        (fun k => piece_pos h hL n k)).unique (expansion_op h hL _)
    · change bracket (involution b L) (motion b 0) (neg b L n) = B (neg b L n)
      rw [comm_neg h hL]
      exact ((hasSum_ite_eq n ((2*b L n) • pos b L n)).congr_fun
        (fun k => piece_neg h hL n k)).unique (expansion_op h hL _)
  have hu := congrArg (fun T : Op Space => T * star (W b L)) he
  rwa [mul_assoc,mul_assoc,Unitary.mul_star_self_of_mem (unitary_W h hL),mul_one,mul_one] at hu

theorem regular : Regular (involution b L - involution b 0) (M b L) (correction h hL) := by
  have he := rigid (unitary_shift h) (shift_mode h) (Kernels.lift (correction h hL))
    (CStarRing.norm_of_mem_unitary (unitary_sign h hL)).le (brackets h hL)
  refine ⟨(correction h hL).continuous,formula h hL,?_⟩
  intro i j
  have hi : involution b 0 = signOp := by rw [involution,start,star_one,one_mul,mul_one]
  rw [he,hi,add_sub_cancel_left,Kernels.lift_matrix]

omit hL in
theorem representation : Representation (realization h) (M b) where
  shift := shift_mode h
  reversal := reversal_mode
  initial := initial_mode b
  analytic := fun _ hx => smooth h hx
  correction := fun _ hx => ⟨correction h hx, regular h hx⟩

omit h hL in
/-- A circle solution with no hypotheses on the coefficients, the basis,
or the kernel. -/
theorem canonical_representation : Representation canonical (M coeff) :=
  representation Picard.flow

end Kpz.Profile.Schur.ComplexKernel
