import Kpz.Profile.WaveContactAdjacent
import Kpz.Profile.WaveContactProbe

/-!
# Uniform changes of one auxiliary charge

Two consecutive heights and two consecutive widths both change
the half-width by one half. Their inverse moments differ, which
accounts for the different powers of the width in the two bounds.
-/

noncomputable section

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Cut.Contact

open Scatter RectangleModule

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {d : ℕ} [NeZero d]
    {a b s t : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {u v : ℝ}


lemma matrix_scale (R : RectangleModule ι d a s) (S : RectangleModule κ d b t)
    (ha : a < d) (hb : b < d) (hd : 2 ≤ d) (hs : d ≤ s)
    (ht : s+a ≤ t+b) (ht' : t+b ≤ s+a+1)
    (htr : trace q = 0) (hq : trace (qᴴ*q) = d)
    {U : unitaryGroup (ι × κ) ℂ} (he : (R.evaluation ha.le).Exchanges (S.evaluation hb.le) u v U)
    (hi : IsUnit (flatten (diagonalAction R.centered S.centered))) {B : ℝ}
    (hc : normalizedHS (Ring.inverse (flatten (diagonalAction R.centered S.centered)))^2 ≤ B) :
    normalizedHS (U.valᴴ * auxHom ι κ (R.action q) * U.val - siteHom ι κ (S.action q))^2 ≤
      8*s^2 * B * (((t:ℝ)+b)-(s+a)+|u-v|)^2 := by
  have hl : (a:ℝ) + 1 ≤ s := by exact_mod_cast ha.trans_le hs
  have h₁ : (s:ℝ)+a ≤ t+b := by exact_mod_cast ht
  have h₂ : (t:ℝ)+b ≤ s+a+1 := by exact_mod_cast ht'
  have hr : halfWidth a s ≤ halfWidth b t := by unfold halfWidth; linarith
  have hw : halfWidth a s + halfWidth b t ≤ 2*s := by unfold halfWidth; linarith
  have hv : halfWidth b t - halfWidth a s + |u-v| ≤ ((t:ℝ)+b)-(s+a)+|u-v| :=
    by unfold halfWidth; linarith
  have hf := total_bound
    (extend_quadratic (R.centered_quadratic ha.le) (auxHom ι κ) conjTranspose_auxHom)
    (extend_quadratic (S.centered_quadratic hb.le) (siteHom ι κ) conjTranspose_siteHom)
    (by unfold halfWidth; positivity) (by unfold halfWidth; positivity)
    hr hi (UnitaryGroup.star_mul_self U) (u := u) (v := v) he.2
  have hg := probe_sharp R S ha.le hb.le hd htr hq he
  refine hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normalizedHS_nonneg _) hf _)
    (by norm_num) |>.trans ?_)
  have h₀ : 0 ≤ halfWidth b t - halfWidth a s + |u-v| := by linarith [abs_nonneg (u-v)]
  have hp : 0 ≤ halfWidth a s + halfWidth b t := by unfold halfWidth; positivity
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hp hw 2)
    (pow_le_pow_left₀ h₀ hv 2) (sq_nonneg _) (sq_nonneg _)) (le_trans (sq_nonneg _) hc)
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num)).trans ?_
  linarith only [hm]

lemma width_discrepancy (R : RectangleModule ι d a s) (S : RectangleModule κ d a t)
    (ha₀ : 1 ≤ a) (ha : a < d) (hd : 2 ≤ d) (hs : d ≤ s)
    (ht : s ≤ t) (ht' : t ≤ s+1)
    (htr : trace q = 0) (hq : trace (qᴴ*q) = d)
    {U : unitaryGroup (ι × κ) ℂ} (he : (R.evaluation ha.le).Exchanges (S.evaluation ha.le) u v U) :
    normalizedHS (U.valᴴ * auxHom ι κ (R.action q) * U.val - siteHom ι κ (S.action q))^2 ≤
      1600*d*Real.log (2*s) * ((t:ℝ)-s+|u-v|)^2 := by
  obtain ⟨hu,hb⟩ := Ward.paired_inverse_uniform R S ha₀ ha (by omega) ht ht'
  refine (matrix_scale R S ha ha hd hs (by omega) (by omega) htr hq he hu hb).trans_eq ?_
  have hp : (0:ℝ)<s := Nat.cast_pos.mpr (by omega)
  field_simp
  ring

lemma height_discrepancy (R : RectangleModule ι d a s) (S : RectangleModule κ d (a+1) s)
    (ha : a < d) (hb : a+1 < d) (hd : 2 ≤ d) (hs : d ≤ s)
    (htr : trace q = 0) (hq : trace (qᴴ*q) = d)
    {U : unitaryGroup (ι × κ) ℂ} (he : (R.evaluation ha.le).Exchanges (S.evaluation hb.le) u u U) :
    normalizedHS (U.valᴴ * auxHom ι κ (R.action q) * U.val - siteHom ι κ (S.action q))^2 ≤
      160*s^2/(d:ℝ) := by
  obtain ⟨hu,hc⟩ := Ward.vertical_inverse R S ha hs
  refine (matrix_scale R S ha hb hd hs (by omega) (by omega) htr hq he hu hc).trans_eq ?_
  rw [sub_self u,abs_zero,Nat.cast_succ]
  ring

end Kpz.Profile.Cut.Contact
