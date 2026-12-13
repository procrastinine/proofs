module

public import Quench.Fields.SpinModes
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A multiplicity bound fixes the central charge

At the spin weight there are eleven ordered descendants at level six.
It suffices that they lie in any common space of dimension at most ten.
The conclusion gives the two null vectors, including their coefficients.
-/

@[expose] public section
noncomputable section
namespace Quench.Virasoro.Primary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {c : ℝ}
    {M : Modes V c} (v : Primary M (1/15))

def sixth : Fin 11 → V :=
  ![M.L (-6) v.v,
    M.L (-5) (M.L (-1) v.v),
    M.L (-4) (M.L (-2) v.v),
    M.L (-4) (M.L (-1) (M.L (-1) v.v)),
    M.L (-3) (M.L (-3) v.v),
    M.L (-3) (M.L (-2) (M.L (-1) v.v)),
    M.L (-3) (M.L (-1) (M.L (-1) (M.L (-1) v.v))),
    M.L (-2) (M.L (-2) (M.L (-2) v.v)),
    M.L (-2) (M.L (-2) (M.L (-1) (M.L (-1) v.v))),
    M.L (-2) (M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) v.v)))),
    M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) v.v)))))]

/-- The coefficient of the sixth power of the first raising mode is one. -/
def null₆ : V :=
  (6304/675 : ℂ) • M.L (-6) v.v +
  (-1792/675 : ℂ) • M.L (-5) (M.L (-1) v.v) +
  (3056/135 : ℂ) • M.L (-4) (M.L (-2) v.v) +
  (-344/15 : ℂ) • M.L (-4) (M.L (-1) (M.L (-1) v.v)) +
  (-16328/2025 : ℂ) • M.L (-3) (M.L (-3) v.v) +
  (2392/675 : ℂ) • M.L (-3) (M.L (-2) (M.L (-1) v.v)) +
  (406/45 : ℂ) • M.L (-3) (M.L (-1) (M.L (-1) (M.L (-1) v.v))) +
  (-2048/375 : ℂ) • M.L (-2) (M.L (-2) (M.L (-2) v.v)) +
  (3472/225 : ℂ) • M.L (-2) (M.L (-2) (M.L (-1) (M.L (-1) v.v))) +
  (-154/15 : ℂ) • M.L (-2) (M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) v.v)))) +
  M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) v.v)))))

theorem charge_of_dependence (e : Primary M (2/5))
    (hd : ¬LinearIndependent ℂ v.sixth) : c = 4/5 ∧ e.null₂ = 0 ∧ v.null₆ = 0 := by
  rw [Fintype.linearIndependent_iff] at hd
  push Not at hd
  obtain ⟨g, hg, i, hi⟩ := hd
  simp only [sixth, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ] at hg
  have rel := v.relation6 e.central_lower
    (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8) (g 9) (g 10)
    (by simp only [add_assoc]; exact hg)
  obtain ⟨key, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := rel
  have hl : g 10 ≠ 0 := by
    intro hz
    apply hi
    fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hz]
  have hc : c = 4/5 := by
    have hk := (mul_eq_zero.mp key).resolve_right hl
    apply Complex.ofReal_injective
    push_cast
    linear_combination hk / 5
  refine ⟨hc, e.thermal_null hc, ?_⟩
  suffices hh : g 10 • v.null₆ = 0 from (smul_eq_zero.mp hh).resolve_left hl
  have hr :
      (g 0) • M.L (-6) v.v +
      (g 1) • M.L (-5) (M.L (-1) v.v) +
      (g 2) • M.L (-4) (M.L (-2) v.v) +
      (g 3) • M.L (-4) (M.L (-1) (M.L (-1) v.v)) +
      (g 4) • M.L (-3) (M.L (-3) v.v) +
      (g 5) • M.L (-3) (M.L (-2) (M.L (-1) v.v)) +
      (g 6) • M.L (-3) (M.L (-1) (M.L (-1) (M.L (-1) v.v))) +
      (g 7) • M.L (-2) (M.L (-2) (M.L (-2) v.v)) +
      (g 8) • M.L (-2) (M.L (-2) (M.L (-1) (M.L (-1) v.v))) +
      (g 9) • M.L (-2) (M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) v.v)))) +
      (g 10) • M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) v.v))))) = 0 := by
    simp only [add_assoc]; exact hg
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hr
  unfold null₆
  rw [← hr]
  module

/-- A sufficient multiplicity test in a fixed charge and opposite chiral sector. -/
theorem charge_of_multiplicity (e : Primary M (2/5))
    (P : Submodule ℂ V) [Module.Finite ℂ P] (dim : Module.finrank ℂ P ≤ 10)
    (hp : ∀ j, v.sixth j ∈ P) : c = 4/5 ∧ e.null₂ = 0 ∧ v.null₆ = 0 := by
  apply v.charge_of_dependence e
  intro h
  let w : Fin 11 → P := fun j => ⟨v.sixth j, hp j⟩
  have hw : LinearIndependent ℂ w := LinearIndependent.of_comp P.subtype h
  have hm := hw.fintype_card_le_finrank.trans dim
  norm_num at hm

end Quench.Virasoro.Primary
