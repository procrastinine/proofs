module

public import Quench.Potts.RowShift
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The momentum on a periodic row

Use the principal argument of the physical translation. Its scaled
momentum n p / (2π) is integral at every length.
-/

@[expose] public section
noncomputable section

open Finset Matrix Complex
namespace Quench.Potts

theorem finRotate_period (n : ℕ) : (finRotate n)^n = 1 := by
  match n with
  | 0 => simp
  | 1 => exact Subsingleton.elim _ _
  | k+2 =>
    have he : orderOf (finRotate (k+2)) = k+2 := by
      rw [isCycle_finRotate.orderOf, support_finRotate, card_univ, Fintype.card_fin]
    simpa only [he] using pow_orderOf_eq_one (finRotate (k+2))

namespace RowLine

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {s : Equiv.Perm J} (L : RowLine C s)

def momentum : ℝ := Complex.arg (L.value ((shift s.symm).map Complex.ofReal))

theorem momentum_mem : L.momentum ∈ Set.Ioc (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

variable [Nonempty C]

theorem physical_shift_exp :
    L.value ((shift s.symm).map Complex.ofReal) = exp (L.momentum * I) := by
  simpa only [L.physical_shift_norm, Complex.ofReal_one, one_mul, momentum] using
    (Complex.norm_mul_exp_arg_mul_I (L.value ((shift s.symm).map Complex.ofReal))).symm

theorem shift_exp :
    L.value ((shift s).map Complex.ofReal) = exp (-(L.momentum * I)) := by
  rw [exp_neg, ← L.physical_shift_exp]
  exact eq_inv_of_mul_eq_one_left L.shift_inverse_value

theorem period_momentum {m : ℕ} (hm : s^m = 1) :
    ∃ j : ℤ, (m : ℝ) * L.momentum = j * (2*Real.pi) := by
  have hs : (s.symm : Equiv.Perm J)^m = 1 := by
    change (s⁻¹)^m = 1
    rw [inv_pow, hm, inv_one]
  have he := L.perm_period L.physical_shift_eigen hs
  rw [L.physical_shift_exp, ← Complex.exp_nat_mul] at he
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp he
  refine ⟨j, ?_⟩
  have hi := congrArg Complex.im hj
  simpa using hi

theorem integer_momentum {n : ℕ} (L : RowLine C (finRotate n)) :
    ∃ j : ℤ, (n : ℝ) * L.momentum / (2*Real.pi) = j := by
  obtain ⟨j, hj⟩ := L.period_momentum (finRotate_period n)
  exact ⟨j, (div_eq_iff (by positivity)).mpr hj⟩

end RowLine

end Quench.Potts
end
