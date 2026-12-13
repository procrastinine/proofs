import Kpz.Profile.WaveAllHeights
import Kpz.Profile.ScatterZof
import Kpz.Profile.ScatterCompression
import Kpz.Rows.ChargeLax

/-!
# Measurable, localized rows in every rectangular representation

For a given rectangle, its representation and centered Lax quadratic
determine a unitary gate at each real rapidity. The two orientations of
the corresponding row have uniform buffer estimates. Both the charge
transport and the decay are statements about this same gate.
-/
noncomputable section

open Matrix Real Kpz.LaxFamily Kpz.Rows Kpz.Rows.Gate Kpz.Lax
open scoped Kronecker

namespace Kpz.Profile

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n d a s : ℕ} [NeZero d]

namespace Scatter.RectangleModule

variable (R : RectangleModule ι d a s) (S : Kpz.LaxFamily.Setting n d)
    (hS : IsDefiningSU S) (ha : a ≤ d) (ha₁ : 1 ≤ a)

lemma positive_width (ha₁ : 1 ≤ a) (s : ℕ) : 0 < halfWidth a s ^ 2 := by
  have : 0 < a := ha₁
  unfold halfWidth
  positivity

include ha₁ in
lemma positive_denom (u : ℝ) (s : ℕ) : 0 < u ^ 2 + halfWidth a s ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (positive_width ha₁ s)

def realGate (ha₁ : 1 ≤ a) (u : ℝ) : Gate ι d where
  R := Rof (R.aux S hS ha) 2 ((a:ℝ) * s / d - (s - (a:ℝ))/2) (halfWidth a s ^ 2) u
  unit_left := (Rof_unitary _ _ _ _ u (positive_denom ha₁ u s) (R.zof_square S hS ha)).1
  unit_right := (Rof_unitary _ _ _ _ u (positive_denom ha₁ u s) (R.zof_square S hS ha)).2

lemma realGate_R (u : ℝ) :
    (R.realGate S hS ha ha₁ u).R =
      Rof (R.aux S hS ha) 2 ((a:ℝ) * s / d - (s - (a:ℝ))/2) (halfWidth a s ^ 2) u := rfl

lemma continuous_realGate :
    Continuous fun u => (R.realGate S hS ha ha₁ u).R := by
  simp only [realGate_R, Rof]
  have hm : Continuous (fun u : ℝ => (↑(Real.sqrt (u^2+halfWidth a s ^ 2)) : ℂ)⁻¹) := by
    apply Continuous.inv₀
    · fun_prop
    intro u
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (positive_denom ha₁ u s)).ne'
  exact hm.smul ((Complex.continuous_ofReal.smul
    (continuous_const (y := (1 : Matrix (ι × Fin d) (ι × Fin d) ℂ)))).add
      (continuous_const (y := Complex.I •
        Zof (R.aux S hS ha) 2 ((a:ℝ)*s/d - (s-(a:ℝ))/2))))

lemma realGate_charge (u : ℝ) (y : Fin n → ℝ) :
    (R.realGate S hS ha ha₁ u).ChargeGate (R.action (S.V.act y)) (S.V.act y)
      (((1 - 2^2 * S.V.cT * S.𝔤.Cadj / 2 / (u^2+halfWidth a s^2)) : ℝ) : ℂ) := by
  rw [← R.aux_act S hS ha]
  constructor
  · exact Rof_comm_of (R.aux S hS ha) _ _ _ _ _ (Xof_comm_act _ y)
  · exact ((lfOnesite n d S ι _ _ _ _ (positive_width ha₁ s) (R.zof_square S hS ha)).2.1 y u).1

lemma realGate_absorption (u : ℝ) :
    (R.realGate S hS ha ha₁ u).Absorbs (Real.sqrt 2)
      (Casimir.decrease d (halfWidth a s ^ 2) u / 2) 1 :=
  (Casimir.real_absorption hS (positive_width ha₁ s) (R.zof_square S hS ha) u
    (R.realGate_R S hS ha ha₁ u)).1

theorem realGate_localization (hs : 1 ≤ s) (u : ℝ) :
    TwoSidedRow (R.realGate S hS ha ha₁ u) (Casimir.lengthConstant d * rowSpan s u) :=
  Casimir.rectangle_localization hS ha₁ ha hs rfl (R.zof_square S hS ha) u
    (R.realGate_R S hS ha ha₁ u)

end Scatter.RectangleModule

open Scatter

variable (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)

omit [NeZero d] in
lemma row_height (i : RowIndex d) : i.1.val + 1 ≤ d := by
  have := i.1.isLt
  omega

def rectangularRows : RowOperators d := fun i u =>
  ((exteriorRectangle (row_height i) (i.2+1)).realGate S hS (row_height i)
    (Nat.succ_pos _) u).Trow

theorem rectangularRows_real :
    RealRows (rectangularRows S hS) (Casimir.lengthConstant d) := by
  intro i
  let R := exteriorRectangle (row_height i) (i.2+1)
  exact ⟨_,inferInstance,inferInstance,inferInstance,
    R.realGate S hS (row_height i) (Nat.succ_pos _),
    R.continuous_realGate S hS (row_height i) (Nat.succ_pos _),fun u =>
      ⟨rfl,R.realGate_localization S hS (row_height i) (Nat.succ_pos _) (Nat.succ_pos _) u⟩⟩

end Kpz.Profile
