import Kpz.ModeExclusion.CountingConvergence

/-!
# Sixth moments of a two-observation difference

One-time bounds suffice. No independence or assumption about the
conditional evolution is needed.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace Kpz.ModeExclusion.Counting

variable {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → ProbabilityMeasure ℝ}
  {Q : ProbabilityMeasure ℝ} {r k : ℕ} {C R : ℝ}

def difference (x : ℝ × ℝ) := x.2 - x.1

lemma difference_measurable : Measurable difference := measurable_snd.sub measurable_fst

def readings (M : Measure (ℝ × ℝ)) [IsProbabilityMeasure M] : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨M,inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ)) difference

lemma cumulant_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hx : AEMeasurable X μ) : cumulant (μ.map X) id = cumulant μ X := by
  simp only [cumulant,raw,id_eq,integral_map hx (by fun_prop : AEStronglyMeasurable
    (fun x : ℝ => x^4) (μ.map X)),integral_map hx (by fun_prop : AEStronglyMeasurable
    (fun x : ℝ => x^2) (μ.map X))]

lemma readings_cumulant (M : Measure (ℝ × ℝ)) [IsProbabilityMeasure M] :
    cumulant (readings M : Measure ℝ) id = cumulant M difference :=
  cumulant_map (μ:=M) difference_measurable.aemeasurable

lemma difference_sixth (x : ℝ × ℝ) :
    difference x ^ 6 ≤ 64 * (x.1^6+x.2^6) := by
  have hg : |difference x| ≤ 2 * max |x.1| |x.2| :=
    (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (le_max_right _ _) (le_max_left _ _))
  have he : max |x.1| |x.2| ^ 6 ≤ x.1^6+x.2^6 := by
    rcases le_total |x.1| |x.2| with h|h
    · rw [max_eq_right h,(show Even 6 by decide).pow_abs]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h,(show Even 6 by decide).pow_abs]
      exact le_add_of_nonneg_right (by positivity)
  rw [← (show Even 6 by decide).pow_abs (difference x)]
  apply (pow_le_pow_left₀ (abs_nonneg _) hg 6).trans
  rw [mul_pow,show (2:ℝ)^6 = 64 by norm_num]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

lemma readings_bound {M : Measure (ℝ × ℝ)} [IsProbabilityMeasure M]
    (hi : ∀ f : ℝ × ℝ → ℝ, Integrable f M)
    (ha : raw M Prod.fst 6 ≤ 16) (hb : raw M Prod.snd 6 ≤ 16) :
    Budget 6 2048 (readings M) := by
  change Integrable (fun x => x^6) (M.map difference) ∧ (∫ x, x^6 ∂M.map difference) ≤ _
  have hm : AEStronglyMeasurable (fun x : ℝ => x^6) (M.map difference) := by fun_prop
  have hd := difference_measurable.aemeasurable (μ:=M)
  rw [integrable_map_measure hm hd,integral_map hd hm]
  refine ⟨hi _,(integral_mono (hi _) (hi _) difference_sixth).trans ?_⟩
  rw [integral_const_mul,integral_add (hi (fun x => x.1^6)) (hi (fun x => x.2^6))]
  unfold raw at ha hb
  linarith

end Kpz.ModeExclusion.Counting
