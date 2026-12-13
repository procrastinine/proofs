module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# The chiral central charge from a pair of highest weights

We use modes on a common invariant domain. Completeness and boundedness
in the ambient Hilbert space are unnecessary. Positive indices lower the
weight. The two lowering operators with indices one and two suffice for
all the linear independence and null vector tests.
-/

@[expose] public section
noncomputable section

namespace Quench.Virasoro
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {c : ℝ}

structure Modes (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (c : ℝ) where
  L : ℤ → V →ₗ[ℂ] V
  bracket : ∀ (m n : ℤ) (v : V),
    L m (L n v) = L n (L m v) + ((m : ℂ) - n) • L (m + n) v +
      (if m + n = 0 then ((m : ℂ)^3 - m) * c / 12 else 0) • v
  adj : ∀ (m : ℤ) (v w : V), ⟪L m v, w⟫_ℂ = ⟪v, L (-m) w⟫_ℂ

structure Primary (M : Modes V c) (h : ℂ) where
  v : V
  unit : ⟪v, v⟫_ℂ = 1
  weight : M.L 0 v = h • v
  high : ∀ m : ℤ, 0 < m → M.L m v = 0

namespace Primary

variable {M : Modes V c} {h : ℂ}

theorem nonzero (v : Primary M h) : v.v ≠ 0 := by
  intro h
  simpa [h] using v.unit

theorem one (v : Primary M h) : M.L 1 v.v = 0 := v.high _ (by norm_num)
theorem two (v : Primary M h) : M.L 2 v.v = 0 := v.high _ (by norm_num)

end Primary

namespace Modes

variable (M : Modes V c)

theorem swapn2_n3 (x : V) :
    M.L (-2) (M.L (-3) x) = M.L (-3) (M.L (-2) x) +
      M.L (-5) x := by
  have h := M.bracket (-2) (-3) x
  norm_num at h
  exact h

theorem swapn1_n3 (x : V) :
    M.L (-1) (M.L (-3) x) = M.L (-3) (M.L (-1) x) +
      (2 : ℂ) • M.L (-4) x := by
  have h := M.bracket (-1) (-3) x
  norm_num at h
  exact h

theorem swapn1_n2 (x : V) :
    M.L (-1) (M.L (-2) x) = M.L (-2) (M.L (-1) x) +
      M.L (-3) x := by
  have h := M.bracket (-1) (-2) x
  norm_num at h
  exact h

theorem swap0_n2 (x : V) :
    M.L 0 (M.L (-2) x) = M.L (-2) (M.L 0 x) +
      (2 : ℂ) • M.L (-2) x := by
  have h := M.bracket 0 (-2) x
  norm_num at h
  exact h

theorem swap0_n1 (x : V) :
    M.L 0 (M.L (-1) x) = M.L (-1) (M.L 0 x) +
      M.L (-1) x := by
  have h := M.bracket 0 (-1) x
  norm_num at h
  exact h

theorem swap1_n1 (x : V) :
    M.L 1 (M.L (-1) x) = M.L (-1) (M.L 1 x) +
      (2 : ℂ) • M.L 0 x := by
  have h := M.bracket 1 (-1) x
  norm_num at h
  exact h

theorem swap1_n2 (x : V) :
    M.L 1 (M.L (-2) x) = M.L (-2) (M.L 1 x) +
      (3 : ℂ) • M.L (-1) x := by
  have h := M.bracket 1 (-2) x
  norm_num at h
  exact h

theorem swap1_n3 (x : V) :
    M.L 1 (M.L (-3) x) = M.L (-3) (M.L 1 x) +
      (4 : ℂ) • M.L (-2) x := by
  have h := M.bracket 1 (-3) x
  norm_num at h
  exact h

theorem swap1_n4 (x : V) :
    M.L 1 (M.L (-4) x) = M.L (-4) (M.L 1 x) +
      (5 : ℂ) • M.L (-3) x := by
  have h := M.bracket 1 (-4) x
  norm_num at h
  exact h

theorem swap1_n5 (x : V) :
    M.L 1 (M.L (-5) x) = M.L (-5) (M.L 1 x) +
      (6 : ℂ) • M.L (-4) x := by
  have h := M.bracket 1 (-5) x
  norm_num at h
  exact h

theorem swap1_n6 (x : V) :
    M.L 1 (M.L (-6) x) = M.L (-6) (M.L 1 x) +
      (7 : ℂ) • M.L (-5) x := by
  have h := M.bracket 1 (-6) x
  norm_num at h
  exact h

theorem swap2_n1 (x : V) :
    M.L 2 (M.L (-1) x) = M.L (-1) (M.L 2 x) +
      (3 : ℂ) • M.L 1 x := by
  have h := M.bracket 2 (-1) x
  norm_num at h
  exact h

theorem swap2_n2 (x : V) :
    M.L 2 (M.L (-2) x) = M.L (-2) (M.L 2 x) +
      (4 : ℂ) • M.L 0 x + ((c:ℂ)/2) • x := by
  have h := M.bracket 2 (-2) x
  norm_num at h
  rw [h]
  module

theorem swap2_n3 (x : V) :
    M.L 2 (M.L (-3) x) = M.L (-3) (M.L 2 x) +
      (5 : ℂ) • M.L (-1) x := by
  have h := M.bracket 2 (-3) x
  norm_num at h
  exact h

theorem swap2_n4 (x : V) :
    M.L 2 (M.L (-4) x) = M.L (-4) (M.L 2 x) +
      (6 : ℂ) • M.L (-2) x := by
  have h := M.bracket 2 (-4) x
  norm_num at h
  exact h

theorem swap2_n5 (x : V) :
    M.L 2 (M.L (-5) x) = M.L (-5) (M.L 2 x) +
      (7 : ℂ) • M.L (-3) x := by
  have h := M.bracket 2 (-5) x
  norm_num at h
  exact h

theorem swap2_n6 (x : V) :
    M.L 2 (M.L (-6) x) = M.L (-6) (M.L 2 x) +
      (8 : ℂ) • M.L (-4) x := by
  have h := M.bracket 2 (-6) x
  norm_num at h
  exact h

end Modes


namespace Primary

variable {M : Modes V c} (v : Primary M (2/5))

/-- Candidate singular vector for the thermal primary. -/
def null₂ :=
  M.L (-2) v.v - (5/6:ℂ) • M.L (-1) (M.L (-1) v.v)

theorem lower_one₂ : M.L 1 v.null₂ = 0 := by
  simp only [null₂, map_sub, map_smul, map_add, Modes.swap1_n2, Modes.swap1_n1,
    Modes.swap0_n1, one, weight, map_zero]
  module

theorem lower_two₂ : M.L 2 v.null₂ = ((c : ℂ)/2 - 2/5) • v.v := by
  simp only [null₂, map_sub, map_smul, map_add, Modes.swap2_n2, Modes.swap2_n1,
    Modes.swap1_n1, two, one, weight, map_zero]
  module

theorem norm₂ : ⟪v.null₂, v.null₂⟫_ℂ = (c:ℂ)/2 - 2/5 := by
  conv_lhs => lhs; unfold null₂
  rw [inner_sub_left, inner_smul_left, M.adj, M.adj, neg_neg, neg_neg, lower_one₂, lower_two₂,
    inner_smul_right, inner_zero_right, unit]
  ring

include v in
theorem central_lower : 4/5 ≤ c := by
  have z := inner_self_nonneg (𝕜 := ℂ) (x := v.null₂)
  rw [norm₂] at z
  change 0 ≤ ((c:ℂ)/2 - 2/5).re at z
  norm_num [Complex.div_re] at z
  linarith

theorem thermal_null (hc : c = 4/5) : v.null₂ = 0 := by
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [norm₂, hc]
  norm_num

end Primary

end Quench.Virasoro
