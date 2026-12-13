module

public import Quench.Thermal.Harmonic

/-!
# Recovering real-time traces from integer harmonics

Convergence of the zero harmonic bounds the mass. The decay of the
limiting harmonics then implies tightness, even when the frequency
support at a given scale is unbounded. Limits of the cosine transforms
are unique by the moment theorem for traces.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace Quench.Thermal

variable {f : ℝ → ℝ} {μ : ℕ → FiniteMeasure ℝ}

def HarmonicLimit (μ : ℕ → FiniteMeasure ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ m, Tendsto (fun i => reading (μ i) m) atTop (𝓝 (harmonic f m))

theorem HarmonicLimit.mass (h : HarmonicLimit μ f) :
    Tendsto (fun i => (μ i : Measure ℝ).real univ) atTop (𝓝 (f 0)) := by
  simpa only [reading_zero,harmonic_zero] using h 0

/-- A family can have a thermodynamic limit even before its limiting
response is known. Decay of the limiting readings suffices for tightness. -/
theorem tight_of_readings {x : ℕ → ℝ}
    (h : ∀ m, Tendsto (fun i => reading (μ i) m) atTop (𝓝 (x m)))
    (hx : Tendsto x atTop (𝓝 0)) : TightFamily μ := by
  constructor
  · have hm : Tendsto (fun i => (μ i : Measure ℝ).real univ) atTop (𝓝 (x 0)) := by
      simpa only [reading_zero] using h 0
    obtain ⟨C,hC⟩ := hm.bddAbove_range
    refine ⟨C.toNNReal, fun i => ?_⟩
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass,
      ← ENNReal.ofReal_toReal (measure_ne_top (μ i : Measure ℝ) univ)]
    exact ENNReal.ofReal_le_ofReal (hC (mem_range_self i))
  intro ε hε
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨m,hm⟩ := (hx.eventually (gt_mem_nhds (half_pos hε'))).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h m).eventually (gt_mem_nhds hm))
  let K := Icc (-(m:ℝ)) m
  have hk (n) (hn : N ≤ n) : (μ n : Measure ℝ) Kᶜ ≤ ε := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top,
      ENNReal.coe_toReal, ← measureReal_def]
    have hs : Kᶜ ⊆ {E | (m:ℝ) ≤ |E|} := by
      intro E hE
      exact le_of_not_gt fun h => hE (abs_le.mp h.le)
    refine (measureReal_mono hs).trans ((reading_tail (μ n) m).trans ?_)
    have he : reading (μ n) m < (ε:ℝ)/2 := hN n hn
    linarith
  have hi (i : ℕ) : ∃ B, IsCompact B ∧ (μ i : Measure ℝ) Bᶜ ≤ ε := by
    obtain ⟨B,hB,hB'⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (μ i : Measure ℝ))) ε (ENNReal.coe_pos.mpr hε)
    exact ⟨B,hB,hB' _ (mem_singleton _)⟩
  choose B hB hB' using hi
  let S := ⋃ i ∈ Iio N, B i
  refine ⟨K ∪ S, isCompact_Icc.union ((finite_Iio N).isCompact_biUnion fun i _ => hB i), fun n => ?_⟩
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rcases le_or_gt N n with hn | hn
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hk n hn)
  · have hs : B n ⊆ K ∪ S := (subset_iUnion₂_of_subset n (mem_Iio.mpr hn)
      (Subset.refl (B n))).trans subset_union_right
    exact (measure_mono (compl_subset_compl.mpr hs)).trans (hB' n)

theorem HarmonicLimit.tight (h : HarmonicLimit μ f) (hf : Trace f) : TightFamily μ :=
  tight_of_readings h hf.decay

theorem tendsto_reading {σ : FiniteMeasure ℝ} {l : Filter ℕ}
    (hμ : Tendsto μ l (𝓝 σ)) (m : ℕ) :
    Tendsto (fun i => reading (μ i) m) l (𝓝 (reading σ m)) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    (BoundedContinuousFunction.ofNormedAddCommGroup (kernel m) (kernel_continuous m) 1
      (fun E => by rw [Real.norm_of_nonneg (kernel_bounds _ _).1];exact (kernel_bounds _ _).2))

theorem exists_spectrum_of_readings {x : ℕ → ℝ}
    (h : ∀ m, Tendsto (fun i => reading (μ i) m) atTop (𝓝 (x m)))
    (hx : Tendsto x atTop (𝓝 0)) :
    ∃ σ : FiniteMeasure ℝ, ∀ m, reading σ m = x m := by
  obtain ⟨S,hS,hm⟩ := (tight_of_readings h hx).compact
  have hit : ∀ᶠ i in atTop, μ i ∈ S := .of_forall hm
  obtain ⟨σ,_,hs⟩ := hS.exists_mapClusterPt_of_frequently hit.frequently
  obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp hs
  exact ⟨σ,fun m => tendsto_nhds_unique (tendsto_reading hu m) ((h m).mono_left hU)⟩

theorem tendsto_cosine {σ : FiniteMeasure ℝ} {l : Filter ℕ}
    (hμ : Tendsto μ l (𝓝 σ)) (t : ℝ) :
    Tendsto (fun i => cosine (μ i) t) l (𝓝 (cosine σ t)) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun E => Real.cos (E*t)) (by fun_prop) 1
      (fun E => Real.abs_cos_le_one _))

theorem HarmonicLimit.cluster (h : HarmonicLimit μ f) (hf : Trace f)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {σ : FiniteMeasure ℝ}
    (hμ : Tendsto μ l (𝓝 σ)) : cosine σ = f := by
  refine (cosine_trace σ).ext hf fun m => ?_
  rw [← reading_eq]
  exact tendsto_nhds_unique (tendsto_reading hμ m) ((h m).mono_left hl)

theorem HarmonicLimit.pointwise (h : HarmonicLimit μ f) (hf : Trace f) (t : ℝ) :
    Tendsto (fun i => cosine (μ i) t) atTop (𝓝 (f t)) := by
  obtain ⟨S,hS,hm⟩ := (h.tight hf).compact
  rw [Metric.tendsto_nhds]
  intro ε hε
  let P (i : ℕ) := dist (cosine (μ i) t) (f t) < ε
  change ∀ᶠ i in atTop, P i
  by_contra hn
  have _ := frequently_iff_neBot.mp (not_eventually.mp hn)
  let l := atTop ⊓ 𝓟 {i | ¬P i}
  have hit : ∀ᶠ i in l, μ i ∈ S := .of_forall hm
  obtain ⟨σ,_,hs⟩ := hS.exists_mapClusterPt_of_frequently hit.frequently
  obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp hs
  have h₁ := tendsto_cosine hu t
  rw [h.cluster hf (hU.trans inf_le_left) hu] at h₁
  have h₂ : ∀ᶠ i in U, ¬P i := le_principal_iff.mp (hU.trans inf_le_right)
  obtain ⟨i,hp,hn⟩ := ((Metric.tendsto_nhds.mp h₁ ε hε).and h₂).exists
  exact hn hp

theorem HarmonicLimit.moving (h : HarmonicLimit μ f) (hf : Trace f)
    {s : ℕ → ℝ} {t : ℝ} (ht : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun i => cosine (μ i) (s i)) atTop (𝓝 (f t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := (hf.decay.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  have hn : Tendsto (fun i => (μ i : Measure ℝ).real univ * (m * |s i - t|) +
      4 * reading (μ i) m + |cosine (μ i) t - f t|) atTop (𝓝 (4 * harmonic f m)) := by
    have hs := (ht.sub_const t).abs
    have hp := ((h.pointwise hf t).sub_const (f t)).abs
    simpa only [sub_self,abs_zero,mul_zero,zero_add,add_zero] using
      (((h.mass.mul (hs.const_mul (m:ℝ))).add ((h m).const_mul 4)).add hp)
  filter_upwards [hn.eventually (gt_mem_nhds (show 4 * harmonic f m < ε by linarith))] with i hi
  refine (dist_triangle _ (cosine (μ i) t) _).trans_lt ?_
  simp only [Real.dist_eq]
  exact (add_le_add_left (cosine_oscillation (μ i) m (s i) t) _).trans_lt hi

theorem harmonicLimit_of_pointwise
    (h : ∀ t, Tendsto (fun i => cosine (μ i) t) atTop (𝓝 (f t))) :
    HarmonicLimit μ f := by
  have hz := h 0
  obtain ⟨C,hC⟩ := hz.bddAbove_range
  intro m
  simp only [reading_eq,harmonic]
  split_ifs with hm
  · exact hz
  have hp : 0 < (m:ℝ) := by positivity
  refine hz.sub (Tendsto.const_mul _ ?_)
  refine tendsto_integral_of_dominated_convergence _ (fun i =>
    ((cosine_trace (μ i)).laplace_integrable hp).aestronglyMeasurable)
    ((decay_integrable hp 0).mul_const C) (fun i => ae_of_all _ fun t => ?_)
    (ae_of_all _ fun t => (h t).const_mul _)
  rw [norm_mul,Real.norm_of_nonneg (decay_pos _ _).le]
  exact mul_le_mul_of_nonneg_left ((cosine_bound _ _).trans
    ((cosine_zero _).symm.le.trans (hC (mem_range_self i)))) (decay_pos _ _).le

end Quench.Thermal
end
