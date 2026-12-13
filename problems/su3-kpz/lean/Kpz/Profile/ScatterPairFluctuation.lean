import Kpz.Profile.ScatterNearExchange
import Kpz.Profile.ScatterPairFactors
import Kpz.Profile.ScatterCrossBound

/-!
# Commutators with the outer moves

In a commutator with the middle registers each outer exchange can
be centered. Independence after the outer partial trace then costs
only the fluctuation of that exchange in Hilbert–Schmidt norm.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Rows.Gate Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n d a s : ℕ} [NeZero d]

lemma commutator_center (A B : Mat ι) (c : ℂ) :
    A*B-B*A = A*(B-c • 1)-(B-c • 1)*A := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  abel

lemma commutator_product (D F B : Mat ι) :
    normalizedHS (D*(F*B)-(F*B)*D) ≤
      normalizedHS (D*F-F*D) * ‖B‖ + ‖F‖ * normalizedHS (D*B-B*D) := by
  rw [show D*(F*B)-(F*B)*D = (D*F-F*D)*B + F*(D*B-B*D) by
    rw [Matrix.sub_mul,Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel]
  exact (normalizedHS_add_le _ _).trans (add_le_add (hs_mul_right _ _) (hs_mul_left _ _))

namespace RectangleModule

variable {R : RectangleModule ι d a s} {M : Mat (ι × ι)}

lemma Simultaneous.front_commutator (h : R.Simultaneous M) (D : Mat (ι × ι)) :
    normalizedHS (middle ι D * front ι M - front ι M * middle ι D) ≤
      2*normalizedHS D * normalizedHS (centeredExchange M) := by
  have hh : R.Simultaneous (centeredExchange M) := h.center _
  have he : front ι (centeredExchange M) = front ι M - tauA M • 1 := by
    rw [centeredExchange,map_sub,map_smul,map_one]
  rw [commutator_center _ _ (tauA M),← he]
  exact (hs_sub _ _).trans_eq (by rw [hh.hs_front,hh.front_hs]; ring)

lemma Simultaneous.back_commutator (h : R.Simultaneous M) (D : Mat (ι × ι)) :
    normalizedHS (middle ι D * back ι M - back ι M * middle ι D) ≤
      2*normalizedHS D * normalizedHS (centeredExchange M) := by
  have hh : R.Simultaneous (centeredExchange M) := h.center _
  have he : back ι (centeredExchange M) = back ι M - tauA M • 1 := by
    rw [centeredExchange,map_sub,map_smul,map_one]
  rw [commutator_center _ _ (tauA M),← he]
  exact (hs_sub _ _).trans_eq (by rw [hh.hs_back,hh.back_hs]; ring)

variable (R) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

lemma centered_outer_bound {w B : ℝ} (hw : |w| ≤ 1/2)
    (hp : ‖R.stripMatrix ha₀ ha (w:ℂ)‖ ≤ 2)
    (hm : ‖R.stripMatrix ha₀ ha ((-w:ℝ):ℂ)‖ ≤ 2) (hB : 0 ≤ B)
    (hp' : normalizedHS (centeredExchange (R.stripMatrix ha₀ ha (w:ℂ))) ≤ B)
    (hm' : normalizedHS (centeredExchange (R.stripMatrix ha₀ ha ((-w:ℝ):ℂ))) ≤ B)
    (D : Mat (ι × ι)) :
    let H := R.outerMove ha₀ ha w
    normalizedHS (middle ι D * H - H * middle ι D) ≤ 8 * normalizedHS D * B := by
  have hw' : |-w| ≤ 1/2 := by rwa [abs_neg]
  have hf := (R.real_simultaneous ha₀ ha (w := -w) (by linarith)).front_commutator D
  have hb := (R.real_simultaneous ha₀ ha (w := w) (by linarith)).back_commutator D
  have h₀ := normalizedHS_nonneg D
  have hf' := hf.trans (mul_le_mul_of_nonneg_left hm' (by positivity))
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hp' (by positivity))
  dsimp only [outerMove]
  rw [← Complex.ofReal_neg]
  refine (commutator_product _ _ _).trans
    ((add_le_add (mul_le_mul hf' ((site_norm_le _).trans hp) (norm_nonneg _) (by positivity))
      (mul_le_mul ((aux_norm_le _).trans hm) hb' (normalizedHS_nonneg _) (by norm_num))).trans_eq ?_)
  ring

include hs in
theorem outer_commutator_bound (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
    {w : ℝ} (hw : |w| ≤ 1/2)
    (hp : ‖R.stripMatrix ha₀ ha (w:ℂ)‖ ≤ 2)
    (hm : ‖R.stripMatrix ha₀ ha ((-w:ℝ):ℂ)‖ ≤ 2) (D : Mat (ι × ι)) :
    let H := R.outerMove ha₀ ha w
    normalizedHS (middle ι D * H - H * middle ι D) ≤
      8 * normalizedHS D * (fluctuationFactor S * logarithm s * |w|) := by
  have hw' : |-w| ≤ 1/2 := by rwa [abs_neg]
  have hp' := R.exchange_fluctuation ha₀ ha hs S hS hw hp
  have hm' := R.exchange_fluctuation ha₀ ha hs S hS hw' hm
  rw [abs_neg] at hm'
  exact R.centered_outer_bound ha₀ ha hw hp hm (by
    have h₁ := fluctuationFactor_nonneg S
    have h₂ := logarithm_nonneg s
    positivity) hp' hm' D

end RectangleModule

end Kpz.Profile.Scatter
