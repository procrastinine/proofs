import Kpz.ModeExclusion.CountingTail

/-!
# Weak convergence with one higher even moment controls the cumulant
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace Kpz.ModeExclusion.Counting

variable {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → ProbabilityMeasure ℝ}
  {Q : ProbabilityMeasure ℝ} {r k : ℕ} {C R : ℝ}

lemma moment_limit (hr : Even r) (hk : Even k) (hkr : k < r)
    (hw : Tendsto P l (𝓝 Q)) (hb : ∀ᶠ i in l, Budget r C (P i)) :
    Tendsto (fun i => ∫ x, x^k ∂(P i : Measure ℝ)) l (𝓝 (∫ x, x^k ∂(Q : Measure ℝ))) := by
  have hQ : Budget r C Q := (closed_budget hr C).mem_of_tendsto hw hb
  have hC : 0 ≤ C := (integral_nonneg (μ:=(Q : Measure ℝ)) fun x =>
    hr.pow_nonneg x).trans hQ.2
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let R := max 1 (4*(C+1)/ε)
  have hR : 1 ≤ R := le_max_left _ _
  have hR' := zero_lt_one.trans_le hR
  have hsmall : C/R < ε/4 := by
    rw [div_lt_iff₀ hR']
    have h := (div_le_iff₀ hε).mp (show 4*(C+1)/ε ≤ R from le_max_right _ _)
    nlinarith
  have hc := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw (clipped k R)
  filter_upwards [hb,(Metric.tendsto_nhds.mp hc) (ε/2) (by positivity)] with i hi hnear
  rw [Real.dist_eq] at hnear ⊢
  obtain ⟨hl,hu⟩ := abs_le.mp (hi.error hr hk hkr hR)
  obtain ⟨hl',hu'⟩ := abs_le.mp (hQ.error hr hk hkr hR)
  rw [abs_lt] at hnear ⊢
  constructor <;> linarith

lemma cumulant_limit (hw : Tendsto P l (𝓝 Q)) (hb : ∀ᶠ i in l, Budget 6 C (P i)) :
    Tendsto (fun i => cumulant (P i : Measure ℝ) id) l (𝓝 (cumulant (Q : Measure ℝ) id)) := by
  have hf := moment_limit (k:=4) (by decide) (by decide) (by decide) hw hb
  have hs := moment_limit (k:=2) (by decide) (by decide) (by decide) hw hb
  exact hf.sub ((hs.pow 2).const_mul 3)

end Kpz.ModeExclusion.Counting
