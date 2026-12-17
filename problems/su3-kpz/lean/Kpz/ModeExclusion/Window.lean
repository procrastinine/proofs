import Kpz.ModeExclusion.ProjectedSignal

/-!
# Boundary errors in a static overlap

A local block lying wholly inside a long interval has its full
covariance with the scalar increment. For a disjoint block that
covariance vanishes. The two small boundary strips have vanishing
effect on the spatial average even under the crude Cauchy–Schwarz
bound for a single block.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion



lemma flat_overlap (x y c : ℝ) :
    (∫ u, (Set.Icc (y-x) (y-x+1)).indicator (fun _ => c) u ∂flat.μ) =
      c * overlap (x-y) := by
  rw [show flat.μ = volume.restrict (Set.Icc (0:ℝ) 1) from rfl,
    setIntegral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
    show Set.Icc (0:ℝ) 1 = Set.Icc 0 (0+1) by simp,overlap_volume,
    show 0-(y-x) = x-y by ring,mul_comm]

lemma boundary_strips {f : ℝ → ℝ} {x y c B δ : ℝ}
    (hδ : 0 < δ) (hf : Integrable f flat.μ) (hb : ∀ u, ‖f u‖ ≤ B)
    (hi : ∀ u, y ≤ x+u → x+u+δ ≤ y+1 → f u = c)
    (ho : ∀ u, x+u+δ ≤ y ∨ y+1 ≤ x+u → f u = 0) :
    ‖(∫ u, f u ∂flat.μ) - c * overlap (x-y)‖ ≤ (B + ‖c‖) * (2 * flat.K * δ) := by
  let W := Set.Icc (y-x) (y-x+1)
  let J := fun a => Set.Icc (a-δ) (a+δ)
  let E := J (y-x) ∪ J (y-x+1)
  let g := fun u => f u - W.indicator (fun _ => c) u
  have e : g = E.indicator g := by
    ext u : 1
    by_cases h : u ∈ E
    · exact (Set.indicator_of_mem h g).symm
    rw [Set.indicator_of_notMem h]
    have h₁ : ¬ (y-x-δ ≤ u ∧ u ≤ y-x+δ) := fun k => h (Or.inl k)
    have h₂ : ¬ (y-x+1-δ ≤ u ∧ u ≤ y-x+1+δ) := fun k => h (Or.inr k)
    by_cases h' : u ∈ W
    · unfold g
      rw [Set.indicator_of_mem h',hi u (by linarith [h'.1]) (by
        by_contra! hn
        exact h₂ ⟨by linarith,by linarith [h'.2]⟩),sub_self]
    · have h₀ : x+u+δ ≤ y ∨ y+1 ≤ x+u := by
        by_contra! hn
        exact h₁ ⟨by linarith [hn.1],by
          by_contra! hl
          exact h' ⟨by linarith,by linarith [hn.2]⟩⟩
      unfold g
      rw [Set.indicator_of_notMem h',ho u h₀,sub_zero]
  have hg : Integrable (W.indicator (fun _ => c)) flat.μ :=
    (integrable_const c).indicator measurableSet_Icc
  rw [← flat_overlap,← integral_sub hf hg]
  change ‖∫ u, g u ∂flat.μ‖ ≤ _
  rw [e,integral_indicator (measurableSet_Icc.union measurableSet_Icc)]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (C:=B+‖c‖)
    (fun u _ => ?_)).trans ?_
  · unfold g
    refine (norm_sub_le _ _).trans (add_le_add (hb u) ?_)
    by_cases h : u ∈ W <;> simp [h]
  · have hB := (norm_nonneg _).trans (hb 0)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (measureReal_union_le _ _).trans ?_
    exact (add_le_add (flat.concentration _ _ hδ) (flat.concentration _ _ hδ)).trans
      (le_of_eq (by ring))

lemma strip_limit (B c r : ℝ) :
    Tendsto (fun n : ℕ => (Real.sqrt n * B + ‖c‖) * (2 * flat.K * (r/n)))
      atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x:=B * (2*flat.K*r))).div_atTop (Real.tendsto_sqrt_atTop.comp h)
  have ht' := (tendsto_const_nhds (x:=‖c‖ * (2*flat.K*r))).div_atTop h
  have he := ht.add ht'
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  dsimp only [Function.comp_apply]
  have hp : 0 < (n:ℝ) := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt hp.le]

end Kpz.ModeExclusion
