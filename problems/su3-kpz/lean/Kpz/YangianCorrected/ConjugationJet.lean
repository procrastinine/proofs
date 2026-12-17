import Kpz.YangianCorrected.Convolution

/-!
# First three coefficients of a formal conjugation

Writing the change of basis as M F = X M determines the coefficients
of F recursively. We keep integer multiples of the logarithm so that
the identities apply over a noncommutative coefficient ring.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Conjugation

open Finset PowerSeries
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A]
variable {M F : PowerSeries A} {X : A}

def secondLog (M : PowerSeries A) :=
  2 * coeff 2 M - coeff 1 M * coeff 1 M

def thirdLog (M : PowerSeries A) :=
  12 * coeff 3 M - 3 * (coeff 1 M * secondLog M + secondLog M * coeff 1 M) -
    2 * (coeff 1 M)^3

structure Carries (M F : PowerSeries A) (X : A) : Prop where
  base : coeff 0 M = 1
  move : M * F = C X * M

namespace Carries

variable (h : Carries M F X)
include h

theorem extraction (n : ℕ) :
    coeff n F = X * coeff n M -
      ∑ i ∈ range n, coeff (i+1) M * coeff (n-(i+1)) F := by
  have he := congrArg (coeff n) h.move
  rw [coeff_C_mul,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ',h.base,Nat.sub_zero,one_mul,add_comm] at he
  exact eq_sub_of_add_eq he

theorem zero : coeff 0 F = X := by
  rw [h.extraction 0,h.base,range_zero,Finset.sum_empty,sub_zero,mul_one]

theorem one : coeff 1 F = -⁅coeff 1 M,X⁆ := by
  simp [h.extraction 1,h.zero,Ring.lie_def]

theorem two : 2 * coeff 2 F =
    ⁅coeff 1 M,⁅coeff 1 M,X⁆⁆ - ⁅secondLog M,X⁆ := by
  rw [h.extraction 2]
  simp only [sum_range_succ,range_zero,Finset.sum_empty,zero_add,
    Nat.reduceSub,Nat.reduceAdd,h.zero,h.one,secondLog,Ring.lie_def]
  noncomm_ring

theorem three : 12 * coeff 3 F =
    3 * (⁅coeff 1 M,⁅secondLog M,X⁆⁆ + ⁅secondLog M,⁅coeff 1 M,X⁆⁆) -
      2 * ⁅coeff 1 M,⁅coeff 1 M,⁅coeff 1 M,X⁆⁆⁆ - ⁅thirdLog M,X⁆ := by
  rw [h.extraction 3]
  simp only [sum_range_succ,range_zero,Finset.sum_empty,zero_add,
    Nat.reduceSub,Nat.reduceAdd,h.extraction 2,h.zero,h.one,thirdLog,secondLog,Ring.lie_def]
  noncomm_ring

end Carries
end Kpz.Yangian.Corrected.Conjugation
