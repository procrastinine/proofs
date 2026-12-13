import Kpz.Profile.ScatterOrbitChannels
import Kpz.Profile.WaveExchange

/-!
# Boundary rectangles give the identity row

An empty rectangle or a rectangle of full height has constant highest
weight. The lowering generators also kill its highest vector, so
cyclicity makes the centered spin scalar. Conjugation by its gate
therefore fixes every observable, even for a rectangle of height zero.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.LaxFamily
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d n a s r : ℕ} [NeZero d]

lemma scalar_row (G : Gate ι d) {c : ℂ} (h : G.R = c • 1) : G.Trow = 1 := by
  have hc (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : G.TcU Y = Y := by
    have he : Commute (siteHom ι (Cfg d r) Y) (G.Ug (r := r)) := by
      change Commute _ (UgOf G.R)
      rw [h, scaled_UgOf]
      apply Commute.smul_right
      simp [UgOf]
    rw [Gate.TcU, Matrix.mul_assoc, he.eq, ← Matrix.mul_assoc, G.Ug_unitary.1,
      Matrix.one_mul, ptrA_siteHomG]
  refine row_eq_of_interval fun p r x hx => ?_
  rw [G.toMat_Trow hx, hc]
  rfl

namespace RectangleModule

variable (R : RectangleModule ι d a s)

lemma uniform_spin {c : ℂ} (h : ∀ i : Fin d, (level a s i:ℂ) = c) :
    R.X = c • 1 := by
  have h₁ (i : Fin d) : R.X i i *ᵥ R.ξ = c • R.ξ := by
    rw [R.toPrimitive.highest.diag, h]
  apply sub_eq_zero.mp
  apply R.cyclic.vanish (R.bracket.sub (Brackets.one.smul _))
  intro i j
  rw [Matrix.sub_apply, Matrix.smul_apply, sub_mulVec, smul_mulVec]
  by_cases hij : i = j
  · subst j
    rw [Matrix.one_apply_eq, one_mulVec, h₁, sub_self]
  rw [Matrix.one_apply_ne hij, zero_mulVec, smul_zero, sub_zero]
  rcases lt_or_gt_of_ne hij with hij | hij
  · apply dotProduct_star_self_eq_zero.mp
    have hc := R.bracket j i i j
    rw [ite_eq_left rfl, ite_eq_left rfl] at hc
    rw [dot_mulVec_conj, R.toPrimitive.star_entry, mulVec_mulVec, sub_eq_iff_eq_add.mp hc,
      add_mulVec, sub_mulVec, h₁, h₁, sub_self, ← mulVec_mulVec,
      R.toPrimitive.highest.kill j i hij, mulVec_zero, add_zero, dotProduct_zero]
  exact R.toPrimitive.highest.kill i j hij

lemma boundary_spin (hb : a = 0 ∨ a = d ∨ s = 0) : ∃ c : ℂ, R.centered = c • 1 := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, ∀ i : Fin d, (level a s i:ℂ) = z := by
    rcases hb with ha | ha | hs
    · exact ⟨0, fun i => by simp [level,ha]⟩
    · exact ⟨s, fun i => by simp [level,ha,i.isLt]⟩
    exact ⟨0, fun i => by simp [level,hs]⟩
  rw [centered, R.uniform_spin hz, ← sub_smul]
  exact ⟨_,rfl⟩

variable (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
  (ha : a ≤ d) (hr : 1 ≤ s+a)

lemma boundary_denom (hr : 1 ≤ s+a) (u : ℝ) : 0 < u^2 + halfWidth a s ^ 2 := by
  have h : 0 < (s:ℝ)+a := by exact_mod_cast hr
  rw [halfWidth]
  positivity

/-- The same real gate, including height zero whenever the width is positive. -/
def extendedGate (hr : 1 ≤ s+a) (u : ℝ) : Gate ι d where
  R := Rof (R.aux S hS ha) 2 ((a:ℝ) * s / d - (s - (a:ℝ))/2) (halfWidth a s ^ 2) u
  unit_left := (Rof_unitary _ _ _ _ u (boundary_denom hr u) (R.zof_square S hS ha)).1
  unit_right := (Rof_unitary _ _ _ _ u (boundary_denom hr u) (R.zof_square S hS ha)).2

lemma extendedGate_R (u : ℝ) :
    (R.extendedGate S hS ha hr u).R = ((Real.sqrt (u ^ 2 + halfWidth a s ^ 2))⁻¹ : ℂ) •
      flatten (spectralFactor R.centered u 0) := R.rof S hS ha u

lemma extendedGate_eq (ha₀ : 1 ≤ a) (u : ℝ) :
    R.extendedGate S hS ha hr u = R.realGate S hS ha ha₀ u := rfl

lemma boundary_row (hb : a = 0 ∨ a = d ∨ s = 0) (u : ℝ) :
    (R.extendedGate S hS ha hr u).Trow = 1 := by
  obtain ⟨z,hz⟩ := R.boundary_spin hb
  refine scalar_row _ (c := ((Real.sqrt (u ^ 2 + halfWidth a s ^ 2))⁻¹ : ℂ) *
    ((u:ℂ) + Complex.I * z)) ?_
  rw [R.extendedGate_R, spectralFactor, zero_add, hz, smul_smul, ← add_smul,
    map_smul, map_one, smul_smul]

end RectangleModule

end Kpz.Profile.Scatter
