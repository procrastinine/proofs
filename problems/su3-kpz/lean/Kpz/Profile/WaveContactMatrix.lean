import Kpz.Profile.WaveContactContraction
import Kpz.Profile.WaveContactTensor
import Kpz.Profile.ScatterInverseMoment
import Kpz.Profile.ScatterCollision

/-!
# Real exchange estimates down to contact

A single inverse moment controls both varying the rapidity at
fixed width and increasing the width by one. The register dimensions
do not occur in the resulting estimate.
-/

noncomputable section

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Cut.Contact


open Scatter RectangleModule

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {d : ℕ} [NeZero d]
    {a s t : ℕ} {q : Matrix (Fin d) (Fin d) ℂ}


omit [NeZero d] in
private lemma scale {E H D C h : ℝ} (ha : a < d) (hs : 1 ≤ s) (ht : s ≤ t)
    (ht' : t ≤ s+1) (hD : 0 ≤ D) (hE : 0 ≤ E) (hH : 0 ≤ H) (hh : 0 ≤ h)
    (he : E ≤ D*((halfWidth a s + halfWidth a t)*(halfWidth a t - halfWidth a s+h)*H))
    (hi : H^2 ≤ C*Real.log (2*s)/(s:ℝ)^2) :
    E^2 ≤ (D*((d:ℝ)+2))^2*C*Real.log (2*s)*((t:ℝ)-s+h)^2 := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : (0:ℝ) < s := zero_lt_one.trans_le hs'
  have ht₀ : (s:ℝ) ≤ t := by exact_mod_cast ht
  have ht₁ : (t:ℝ) ≤ s+1 := by exact_mod_cast ht'
  have ha' : (a:ℝ) ≤ d := by exact_mod_cast ha.le
  have h₀ : 0 ≤ halfWidth a s := by unfold halfWidth; positivity
  have h₁ : halfWidth a s ≤ halfWidth a t := by unfold halfWidth; gcongr
  have h₂ : halfWidth a s + halfWidth a t ≤ ((d:ℝ)+2)*s := by
    unfold halfWidth
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have h₃ : halfWidth a t - halfWidth a s + h ≤ (t:ℝ)-s+h := by unfold halfWidth; linarith
  have h₄ : 0 ≤ halfWidth a t - halfWidth a s+h := by linarith
  have h₅ : 0 ≤ halfWidth a t := h₀.trans h₁
  have h' : E ≤ D*((((d:ℝ)+2)*s)*((t:ℝ)-s+h)*H) := he.trans (by gcongr)
  refine (pow_le_pow_left₀ hE h' 2).trans ?_
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  field_simp

theorem matrix_bound (q : Matrix (Fin d) (Fin d) ℂ) (htr : trace q = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
        [Fintype κ] [DecidableEq κ] [Nonempty κ] (a s t : ℕ)
        (R : RectangleModule ι d a s) (S : RectangleModule κ d a t)
        (_ha₀ : 1 ≤ a) (ha : a < d) (_hs : 1 ≤ s) (_ht : s ≤ t) (_ht' : t ≤ s+1)
        (u v : ℝ) (U : unitaryGroup (ι × κ) ℂ),
        (R.evaluation ha.le).Exchanges (S.evaluation ha.le) u v U →
        normalizedHS (U.valᴴ * auxHom ι κ (R.action q) * U.val - siteHom ι κ (S.action q))^2 ≤
          C * Real.log (2*s) * ((t:ℝ)-s+|u-v|)^2 := by
  obtain ⟨B,hB,hw⟩ := paired_inverse_moment d
  let D := contractionCost q
  have hD : 0 ≤ D := contractionCost_nonneg q
  refine ⟨1+(D*((d:ℝ)+2))^2*B,by positivity,?_⟩
  intro ι κ _ _ _ _ _ _ a s t R S ha₀ ha hs ht ht' u v U h
  obtain ⟨hu,hi⟩ := hw ι κ a s t R S ha₀ ha hs ht ht'
  have he := total_bound
    (extend_quadratic (R.centered_quadratic ha.le) (auxHom ι κ) conjTranspose_auxHom)
    (extend_quadratic (S.centered_quadratic ha.le) (siteHom ι κ) conjTranspose_siteHom)
    (by unfold halfWidth; positivity) (by unfold halfWidth; positivity)
    (by unfold halfWidth; gcongr) hu (UnitaryGroup.star_mul_self U) (u := u) (v := v) h.2
  have h' := (probe_change R S htr U.val).trans (mul_le_mul_of_nonneg_left he hD)
  have hlog : 0 ≤ Real.log (2*s) := Real.log_nonneg
    (by have h : (1:ℝ) ≤ s := by exact_mod_cast hs
        linarith)
  refine (scale ha hs ht ht' hD (normalizedHS_nonneg _) (normalizedHS_nonneg _)
    (abs_nonneg _) h' hi).trans ?_
  gcongr
  exact le_add_of_nonneg_left zero_le_one

end Kpz.Profile.Cut.Contact
