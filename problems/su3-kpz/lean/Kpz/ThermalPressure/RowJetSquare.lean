import Kpz.ThermalPressure.RowImaginary

/-!
# Square moments of arbitrary finite phase derivatives
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}

open Angle


namespace PhaseEnergy

variable {f : ℂ → ℂ} {C : ℝ}
attribute [local irreducible] stripPhase pathDerivative

def jetRadius (j : ℕ) := (1/4:ℝ)/2^j

def jetCost : ℕ → ℝ
  | 0 => 1
  | j+1 => (2 / jetRadius (j+1))^2 * jetCost j

lemma radius_positive (j : ℕ) : 0 < jetRadius j := by unfold jetRadius; positivity

lemma radius_small (j : ℕ) : jetRadius j ≤ 1/4 :=
  div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

lemma jetCost_nonneg (j : ℕ) : 0 ≤ jetCost j := by
  induction j with
  | zero => simp [jetCost]
  | succ j ih => exact mul_nonneg (sq_nonneg _) ih

lemma jet_mean (h : StripMean μ F) (j : ℕ) :
    StripMean μ (fun w => (pathDerivative^[j]) (F w)) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    simp_rw [Function.iterate_succ_apply']
    exact ih.step

lemma jet_eq (h : StripMean μ F) (hz : z ∈ strip) (j : ℕ) (w : Ω) :
    (pathDerivative^[j]) (F w) z = iteratedDeriv j (F w) z := by
  induction j generalizing F with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply,iteratedDeriv_succ',(h.eqOn w hz).iteratedDeriv_eq j]
    exact ih h.step

lemma circle_inside {j : ℕ} (hz : ‖z‖ ≤ jetRadius (j+1))
    {u : ℂ} (hu : u ∈ closedBall z (jetRadius (j+1))) : ‖u‖ ≤ jetRadius j := by
  have hi := (dist_triangle u z 0).trans (add_le_add (mem_closedBall.mp hu)
    (show dist z 0 ≤ jetRadius (j+1) by rwa [dist_zero_right]))
  rw [dist_zero_right] at hi
  exact hi.trans_eq (by simp only [jetRadius,pow_succ];field_simp;ring)

lemma jet_inside {j : ℕ} (hz : ‖z‖ ≤ jetRadius j) : z ∈ strip :=
  lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans (hz.trans (radius_small _)))
    (by norm_num : (1:ℝ)/4 < 1/2)

omit [IsFiniteMeasure μ] in
lemma jet_base (h : PhaseEnergy μ F T B) (ht : 1/2 ≤ T) (hz : ‖z‖ ≤ jetRadius 0) :
    Integrable (fun w => |(stripPhase (F w) z).im|^2) μ ∧
    (∫ w, |(stripPhase (F w) z).im|^2 ∂μ) ≤ B := by
  have hm := lift_measurable h.measurable
  obtain ⟨ha,hb⟩ := h.energy z
    (((Complex.abs_im_le_norm _).trans (hz.trans (radius_small _))).trans (by linarith))
  have he w := imaginary (h.phase w) (jet_inside hz)
  have hi : Integrable (fun w => |(stripPhase (F w) z).im|^2) μ :=
    ha.mono' (((hm.comp measurable_prodMk_right).im.abs.pow_const _).aestronglyMeasurable)
      (.of_forall fun w => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he w))
  exact ⟨hi,(integral_mono hi ha he).trans hb⟩

theorem jet_succ (h : PhaseEnergy μ F T B) (ht : 1/2 ≤ T)
    (hp : StripMean μ (fun w => stripPhase (F w)))
    (j : ℕ) (hz : ‖z‖ ≤ jetRadius (j+1)) :
    let G := fun w => (pathDerivative^[j+1]) (stripPhase (F w)) z
    Integrable (fun w => ‖G w‖^2) μ ∧
    (∫ w, ‖G w‖^2 ∂μ) ≤ jetCost (j+1)*B := by
  induction j generalizing z with
  | zero =>
    simp only [jetCost,mul_one]
    exact derivative_square hp (radius_positive 1)
      (fun _ hu => jet_inside (circle_inside hz hu))
      (fun u hu => h.jet_base ht (circle_inside hz (sphere_subset_closedBall hu)))
  | succ j ih =>
    have H := jet_mean hp (j+1)
    have hc := radius_positive (j+1+1)
    have hs : closedBall z (jetRadius (j+1+1)) ⊆ strip :=
      fun _ hu => jet_inside (circle_inside hz hu)
    simp only [Function.iterate_succ_apply' _ (j+1)]
    rw [jetCost,mul_assoc]
    refine derivative_square H hc hs ?_
    intro u hu
    obtain ⟨hi,hb⟩ := ih (circle_inside hz (sphere_subset_closedBall hu))
    let G := fun w => (pathDerivative^[j+1]) (stripPhase (F w)) u
    have he w := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (G w)) 2
    have hg : Integrable (fun w => |(G w).im|^2) μ :=
      hi.mono' (((H.measurable.comp measurable_prodMk_right).im.abs.pow_const _).aestronglyMeasurable)
        (.of_forall fun w => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he w))
    exact ⟨hg,(integral_mono hg hi he).trans hb⟩

end PhaseEnergy

end Kpz.ThermalPressure
