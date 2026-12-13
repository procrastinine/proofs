import Kpz.Profile.WavePotentialForm
import Kpz.Profile.CoherentFrame

/-!
# Poincaré inequality on one register

For an irreducible auxiliary representation the Casimir has a gap
above the scalar matrices. Applying its spectral decomposition to
one register bounds the fluctuation around the partial trace by
the commutator energy, with an arbitrary spectator register.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Rows.Gate

open scoped Kronecker

namespace Kpz.Profile.Scatter

open Casimir

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d : ℕ} {S : Kpz.LaxFamily.Setting n d}
  (A : Rep S.𝔤 ι)

lemma centered_component (j : Mode A) (X : Matrix (ι × κ) (ι × κ) ℂ) :
    part A j (X - siteHom ι κ (ptrA X)) = if value A j = 0 then 0 else part A j X := by
  refine blkM_ext fun b b' => ?_
  split <;> rename_i h
  · simp only [part,liftLin_apply,blkM_liftL,center_block,component_center,h,ite_true]
    rfl
  simp only [part,liftLin_apply,blkM_liftL,center_block,component_center,ite_eq_right h]

lemma casimir_poincare (hS : IsDefiningSU S) (X : Matrix (ι × κ) (ι × κ) ℂ) :
    hn (X - siteHom ι κ (ptrA X))^2 ≤
      2 * ∑ b, hn (auxHom ι κ (A.T b) * X - X * auxHom ι κ (A.T b))^2 := by
  change _ ≤ 2 * ∑ b, hn (adM (A.T b ⊗ₖ 1) X)^2
  rw [← lifted_form A,← part_energy,← part_mass A (X - _),Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [centered_component]
  split
  next hj => simp [hj,hn]
  next hj =>
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [mode_gap (A := A) hS j hj])

lemma normalized_poincare (hS : IsDefiningSU S) (X : Matrix (ι × κ) (ι × κ) ℂ) :
    normalizedHS (X - siteHom ι κ (ptrA X))^2 ≤
      2 * ∑ b, normalizedHS (auxHom ι κ (A.T b) * X - X * auxHom ι κ (A.T b))^2 := by
  simp only [normalizedHS,div_pow,← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (casimir_poincare A hS X) (sq_nonneg _)

end Kpz.Profile.Scatter
