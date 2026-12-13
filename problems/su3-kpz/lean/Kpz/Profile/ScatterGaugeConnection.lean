import Kpz.Profile.ScatterGaugePair

/-!
# Differentiability of the two-slice correlation

Each finite sample uses a compact probability space, so continuity
suffices to justify differentiation under the integral. The relative
rotation is retained as a single remainder.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Gauge
open Coherent

variable {E Ω : Type} [NormedRing E] [NormedAlgebra ℝ E]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
lemma at_time {F : Type} [TopologicalSpace F] {X : ℝ → Ω → F}
    (hx : Continuous (Function.uncurry X)) (s : ℝ) : Continuous (X s) :=
  hx.comp (continuous_const.prodMk continuous_id)

lemma average_deriv {f g : ℝ → Ω → ℝ} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (hd : ∀ s z, HasDerivAt (fun t => f t z) (g s z) s)
    (s : ℝ) : HasDerivAt (fun t => ∫ z, f t z ∂μ) (∫ z, g s z ∂μ) s := by
  obtain ⟨K,hK⟩ := ((isCompact_Icc (a := s-1) (b := s+1)).prod
    (isCompact_univ (X := Ω))).exists_bound_of_continuousOn hg.continuousOn
  have hs : Icc (s-1) (s+1) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    hs (.of_forall fun t => (integrable_cont (at_time hf t)).aestronglyMeasurable)
    (integrable_cont (at_time hf s)) (integrable_cont (at_time hg s)).aestronglyMeasurable
    (.of_forall fun z t ht => hK (t,z) ⟨ht,mem_univ _⟩) (integrable_const K)
    (.of_forall fun z t _ => hd t z)).2

variable {X Y X' Y' A B M H : ℝ → Ω → E} {T : E →L[ℝ] ℝ} {R : ℝ}

omit [MeasurableSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
lemma remainder_cont (T : E →L[ℝ] ℝ)
    (hx : Continuous (Function.uncurry X)) (hy : Continuous (Function.uncurry Y))
    (ha : Continuous (Function.uncurry A)) (hb : Continuous (Function.uncurry B))
    (hh : Continuous (Function.uncurry H)) :
    Continuous (fun p : ℝ × Ω =>
      remainder T (X p.1 p.2) (Y p.1 p.2) (A p.1 p.2) (B p.1 p.2) (H p.1 p.2)) :=
  ((T.continuous.comp (ha.mul hy)).add (T.continuous.comp (hx.mul hb))).add
    (T.continuous.comp (hx.mul ((hy.mul hh).sub (hh.mul hy))))

theorem mixed_deriv (ht : Cyclic T)
    (hx : Continuous (Function.uncurry X)) (hy : Continuous (Function.uncurry Y))
    (hx' : Continuous (Function.uncurry X')) (hy' : Continuous (Function.uncurry Y'))
    (ha : Continuous (Function.uncurry A)) (hb : Continuous (Function.uncurry B))
    (hh : Continuous (Function.uncurry H))
    (hd : ∀ s z, HasDerivAt (fun t => X t z) (turn (X s z) (M s z) +
      R⁻¹ • A s z + R • X' s z) s)
    (he : ∀ s z, HasDerivAt (fun t => Y t z) (turn (Y s z) (M s z + R⁻¹ • H s z) +
      R⁻¹ • B s z + R • Y' s z) s) (s : ℝ) :
    HasDerivAt (mixed μ T X Y)
      (R * (mixed μ T X' Y s + mixed μ T X Y' s) +
        R⁻¹ * ∫ z, remainder T (X s z) (Y s z) (A s z) (B s z) (H s z) ∂μ) s := by
  let f := fun t z => T (X t z*Y t z)
  let U := fun t z => T (X' t z*Y t z)
  let V := fun t z => T (X t z*Y' t z)
  let W := fun t z => remainder T (X t z) (Y t z) (A t z) (B t z) (H t z)
  let g := fun t z => R*(U t z+V t z)+R⁻¹*W t z
  have hu : Continuous (Function.uncurry U) := T.continuous.comp (hx'.mul hy)
  have hv : Continuous (Function.uncurry V) := T.continuous.comp (hx.mul hy')
  have hw : Continuous (Function.uncurry W) := remainder_cont T hx hy ha hb hh
  have hf : Continuous (Function.uncurry f) := T.continuous.comp (hx.mul hy)
  have hg : Continuous (Function.uncurry g) :=
    (continuous_const.mul (hu.add hv)).add (continuous_const.mul hw)
  have h := average_deriv (μ := μ) hf hg (fun t z => ht.derivative (hd t z) (he t z)) s
  have hi := integrable_cont (ν := μ) (at_time hu s)
  have hj := integrable_cont (ν := μ) (at_time hv s)
  have hk := integrable_cont (ν := μ) (at_time hw s)
  have hij : Integrable (fun z => U s z + V s z) μ := hi.add hj
  unfold g at h
  rw [integral_add (hij.const_mul R) (hk.const_mul R⁻¹),integral_const_mul,
    integral_const_mul,integral_add hi hj] at h
  exact h

end Kpz.Profile.Gauge
