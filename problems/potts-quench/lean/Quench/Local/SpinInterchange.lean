module

public import Quench.Local.MiddleSpin

/-!
# A three-spin interchange for all integers q

One middle-site gate works simultaneously at every pair of endpoint
colours, even when the coupling vanishes, becomes negative, or the usual
formula for the gate would require division by zero.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.LocalQuench

open Matrix ComplexConjugate
namespace Swap

open Flip
variable {C : Type*} [Fintype C] [DecidableEq C] {z w s : ℂ}

theorem Coeff.diagonal (h : Coeff (Fintype.card C) z w s)
    (hz : UnitPhase z) (hw : UnitPhase w) (a i j : C) :
    middle z w a a i j + s * ∑ k, middle w z a a j k =
    middle w z a a i j + s * ∑ k, middle w z a a i k := by
  rw [same_row hw hz, same_row hw hz, same_entry, same_entry]
  unfold UnitPhase at *
  linear_combination (ind i a - ind j a) * (hz - hw - (conj z + conj w) * h.left)

theorem Coeff.distinct (h : Coeff (Fintype.card C) z w s) {a c : C}
    (hac : a ≠ c) (i j : C) :
    middle z w a c i j + s * ∑ k, middle w z c a j k =
    middle w z a c i j + s * ∑ k, middle w z a c i k := by
  rw [split_row w z hac.symm, split_row w z hac, split_entry z w hac, split_entry w z hac]
  simp only [map_sub, map_one]
  linear_combination (ind j a - ind i c) * h.left + (ind j c - ind i a) * h.right

theorem Coeff.intertwine (h : Coeff (Fintype.card C) z w s)
    (hz : UnitPhase z) (hw : UnitPhase w) (a c : C) :
    gate C s * middle z w a c = middle w z a c * gate C s := by
  unfold gate
  rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  ext i j
  have hsum : ∑ k, middle z w a c k j = ∑ k, middle w z c a j k :=
    sum_congr rfl fun k _ => transpose_middle z w a c k j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, ones,
    Matrix.of_apply, one_mul, mul_one, hsum, smul_eq_mul]
  by_cases ha : a = c
  · subst c; exact h.diagonal hz hw a i j
  · exact h.distinct ha i j

/-- The local Potts interchange, uniform in both endpoints and the size of the
phase change. -/
theorem interchange (C : Type*) [DecidableEq C] [Fintype C] [Nonempty C]
    (hz : UnitPhase z) (hw : UnitPhase w) :
    ∃ U : Matrix C C ℂ, star U * U = 1 ∧ U * star U = 1 ∧
      ∀ a c : C, U * middle z w a c * star U = middle w z a c := by
  obtain ⟨s, h⟩ := coeff_exists (Q := Fintype.card C) (by simp)
    (by exact_mod_cast Fintype.card_ne_zero) hz hw
  refine ⟨gate C s, h.unitary.1, h.unitary.2, fun a c => ?_⟩
  rw [h.intertwine hz hw, Matrix.mul_assoc, h.unitary.2, mul_one]
end Swap

end Quench.LocalQuench
end
