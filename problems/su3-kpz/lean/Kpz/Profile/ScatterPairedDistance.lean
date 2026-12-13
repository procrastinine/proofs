import Kpz.Profile.ScatterPairLocal
import Kpz.Profile.ScatterPairEndpoint
import Kpz.Profile.ScatterMetricLog

/-!
# Uniform comparison of a shifted pair with a real pair

Use a common metric realization of the cut distances. Subdivision
integrates the local bound up to distance s⁻¹⁰ from the endpoint,
and the polynomial estimate at first shift zero treats the rest.
The resulting bound is uniform in rapidity and in the shift.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Braid

variable {n d s : ℕ} [NeZero d]

def pairedFactor (S : Kpz.LaxFamily.Setting n d) :=
  1 + 20*localPairFactor S + 2*Real.sqrt (mixedFactor d)/(Real.log 2)^2

lemma pairedFactor_pos (S : Kpz.LaxFamily.Setting n d) : 0 < pairedFactor S := by
  have h := localPairFactor_nonneg S
  unfold pairedFactor
  positivity

lemma paired_scalar (S : Kpz.LaxFamily.Setting n d) (hs : 1 ≤ s)
    {L b : ℝ} (hb : 0 ≤ b) (hl : L ≤ 10*Real.log (2*(s:ℝ))) :
    2 * (localPairFactor S * Real.log (2*(s:ℝ)) * b) * L + 2*Real.sqrt (mixedFactor d)*b ≤
      pairedFactor S * Real.log (2*(s:ℝ))^2 * b := by
  have h₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ 2*s by linarith)
  have hL := hp.trans_le h₂
  have hc := localPairFactor_nonneg S
  have he : 2 * Real.sqrt (mixedFactor d)*b ≤
      2*Real.sqrt (mixedFactor d)/(Real.log 2)^2 * Real.log (2*(s:ℝ))^2 * b := by
    apply mul_le_mul_of_nonneg_right _ hb
    exact le_trans (le_of_eq (div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')).symm)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h₂ _) (by positivity))
  have h := add_le_add (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 2 * (localPairFactor S * Real.log (2*(s:ℝ)) * b))) he
  refine h.trans ?_
  unfold pairedFactor
  nlinarith only [show 0 ≤ Real.log (2*(s:ℝ))^2 * b by positivity]

theorem paired_distance (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (a s : ℕ) (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (_hs : 1 ≤ s)
      (u : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) (_hq : q.IsHermitian) (_htr : trace q = 0)
      (E : Type) [PseudoMetricSpace E] (f : Ico (0:ℝ) 1 → E)
      (_hf : ∀ x y : Ico (0:ℝ) 1, dist (f x) (f y) =
        normalizedHS (Cut.discrepancy (R.crossingUnitary ha₀ ha u u x y)
          (front ι (R.pairCharge q)) (back ι (R.pairCharge q))))
      (t : Ico (0:ℝ) 1),
      dist (f ⟨0,by simp⟩) (f t) ≤ C * Real.log (2*(s:ℝ))^2 * ‖q‖ := by
  refine ⟨pairedFactor S,pairedFactor_pos S,?_⟩
  intro ι _ _ _ a s R ha₀ ha hs u q hq htr E _ f hf t
  obtain ⟨δ,hδ,h⟩ := R.pairDistance_local ha₀ ha hs S hS
  have hc : 0 ≤ localPairFactor S * Real.log (2*(s:ℝ)) * ‖q‖ := by
    have h₁ := localPairFactor_nonneg S
    rw [← logarithm_sq hs]
    positivity
  obtain ⟨x,hx,hd,hl⟩ := near_point hs t.2
  have he := distance_log f hc hδ (fun a b hab hba => by
    rw [hf]
    exact h a.2 b.2 hab hba u q hq htr) ⟨x,hx⟩
  rw [hf] at he ⊢
  exact (R.pairDistance_end ha₀ ha hs u hq htr hx t.2 hd).trans
    ((add_le_add he le_rfl).trans (paired_scalar S hs (norm_nonneg q) hl))

end Kpz.Profile.Scatter
