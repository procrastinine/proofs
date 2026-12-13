module

public import Kpz.Profile.WaveSphereQuadrant
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Continuous fields for the dyadic reflection scheme

An interpolant depends measurably on the two boundary paths. To pass
from pointwise measurability to the compact-open Borel space, we
write the interpolants locally as finite sums of triangular functions.
-/

@[expose] public section

noncomputable section

open scoped NNReal
open Real Matrix Filter Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace Kpz.Profile.Sphere

open Steps Kpz.Profile.Sphere.Dyadic

namespace Dyadic

variable {i j k m N n : ℕ} {s t : ℝ} {D : ℕ → Boundary n}

private def hat (m i : ℕ) (s : ℝ) := max 0 (1-|s/step m - i|)

private lemma hat_continuous (m i : ℕ) : Continuous (hat m i) := by
  unfold hat
  fun_prop

private lemma hat_support (m i : ℕ) (hs : 0 ≤ s) :
    hat m i s = (if i=index m s then 1-weight m s else 0) +
      (if i=index m s+1 then weight m s else 0) := by
  have ⟨hl,hr⟩ := weight_range m hs
  have he : s/step m = (index m s:ℝ) + weight m s := by unfold weight; ring
  unfold hat
  rw [he]
  by_cases hi : i = index m s
  · rw [ite_eq_left hi,ite_eq_right (by omega),hi,add_zero,add_sub_cancel_left,
      abs_of_nonneg hl,max_eq_right (by linarith)]
  rw [ite_eq_right hi,zero_add]
  by_cases hi' : i = index m s+1
  · rw [ite_eq_left hi',hi',Nat.cast_add,Nat.cast_one,abs_of_nonpos (by linarith),
      max_eq_right (by linarith)]
    ring
  rw [ite_eq_right hi',max_eq_left]
  rcases lt_or_ge i (index m s) with h|h
  · have hh : (i:ℝ)+1 ≤ index m s := by exact_mod_cast h
    linarith [le_abs_self ((index m s:ℝ) + weight m s - i)]
  have hh : (index m s:ℝ)+2 ≤ i := by exact_mod_cast (show index m s+2 ≤ i by omega)
  linarith [neg_le_abs ((index m s:ℝ) + weight m s - i)]

private lemma hat_sum (m : ℕ) (hs : 0 ≤ s) (hi : index m s < N) (F : ℕ → Vec n) :
    (∑ i ∈ Finset.range (N+1), hat m i s • F i) =
      blend (weight m s) (F (index m s)) (F (index m s+1)) := by
  simp_rw [hat_support _ _ hs,add_smul,ite_smul,zero_smul]
  simp [Finset.sum_add_distrib,blend,hi,Nat.lt_succ_of_lt hi]

private lemma continuous_blend {A : Type*} [TopologicalSpace A] (m : ℕ)
    {x : A → ℝ} (hx : Continuous x) (hn : ∀ p, 0 ≤ x p)
    (F : ℕ → A → Vec n) (hf : ∀ i, Continuous (F i)) :
    Continuous (fun p => blend (weight m (x p))
      (F (index m (x p)) p) (F (index m (x p)+1) p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let N := index m (x p)+1
  have hc : Continuous (fun y => ∑ i ∈ Finset.range (N+1), hat m i (x y) • F i y) :=
    continuous_finsetSum _ fun i _ => ((hat_continuous m i).comp hx).smul (hf i)
  apply hc.continuousAt.congr
  filter_upwards [hx.continuousAt.eventually (gt_mem_nhds
    (show x p < node m N from (index_loc m (hn p)).2))] with y hy
  have hi : index m (x y) < N := lt_of_not_ge fun h =>
    not_lt_of_ge ((node_mono m h).trans (index_loc m (hn y)).1) hy
  exact hat_sum _ (hn y) hi (fun i => F i y)

theorem continuous_interpolate (D : ℕ → Boundary n) (m : ℕ) :
    Continuous (fun p : Quadrant => interpolate D m p.1 p.2) := by
  apply continuous_blend m (NNReal.continuous_coe.comp continuous_snd)
    (fun p : Quadrant => p.2.2)
    (fun j p => blend (weight m p.1)
      ((D m).grid (index m p.1) j) ((D m).grid (index m p.1+1) j))
  intro j
  exact continuous_blend m (NNReal.continuous_coe.comp continuous_fst)
    (fun p : Quadrant => p.1.2) (fun i _ => (D m).grid i j) (fun _ => continuous_const)

/-- The continuous bilinear interpolant of the level-`m` grid. -/
def field (D : ℕ → Boundary n) (m : ℕ) : C(Quadrant,Vec n) :=
  ⟨fun p => interpolate D m p.1 p.2,continuous_interpolate D m⟩

/-- The limit in the compact-open topology, whenever it exists. -/
def result (D : ℕ → Boundary n) : C(Quadrant,Vec n) := limUnder atTop (field D)

private theorem Converges.field_tendsto (hc : Converges D) :
    Tendsto (field D) atTop (𝓝 ⟨fun p => limit D p.1 p.2,hc.continuous⟩) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  have hf : Continuous (fun p : Quadrant => max (p.1:ℝ) (p.2:ℝ)) :=
    (NNReal.continuous_coe.comp continuous_fst).max (NNReal.continuous_coe.comp continuous_snd)
  obtain ⟨S,hS⟩ := hK.bddAbove_image hf.continuousOn
  obtain ⟨L,_,_,he⟩ := hc.estimate S (1/4) (by norm_num) (by norm_num)
  have ht : Tendsto (fun m => L*step m ^ (1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (power_zero (show (0:ℝ) < 1/4 by norm_num)).const_mul L
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [he,ht.eventually (gt_mem_nhds hε)] with m hm h
  intro p hp
  have hs : max (p.1:ℝ) (p.2:ℝ) ≤ S := hS ⟨p,hp,rfl⟩
  rw [dist_comm]
  exact (hm _ ⟨p.1.2,(le_max_left _ _).trans hs⟩ _ ⟨p.2.2,(le_max_right _ _).trans hs⟩).trans_lt h

theorem Converges.compact_open (hc : Converges D) :
    Tendsto (field D) atTop (𝓝 (result D)) :=
  tendsto_nhds_limUnder ⟨_,hc.field_tendsto⟩

theorem Converges.result_apply (hc : Converges D) (p : Quadrant) :
    result D p = limit D p.1 p.2 := by
  have he := tendsto_nhds_unique hc.compact_open hc.field_tendsto
  exact congrArg (fun f : C(Quadrant,Vec n) => f p) he

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Ω → ℕ → Boundary n}

private lemma measure_reflect :
    Measurable (fun y : Vec n × Vec n × Vec n => reflect y.1 y.2.1 y.2.2) := by
  have hf : Continuous (fun y : Vec n × Vec n × Vec n => 2 * ⟪y.2.1+y.2.2,y.1⟫) := by
    fun_prop
  have hg : Continuous (fun y : Vec n × Vec n × Vec n => ‖y.2.1+y.2.2‖^2) := by
    fun_prop
  exact ((hf.measurable.div hg.measurable).smul
    (measurable_snd.fst.add measurable_snd.snd)).sub measurable_fst

lemma grid_measurable (m : ℕ) (ha : ∀ i, Measurable (fun ω => (E ω m).a.x i))
    (hb : ∀ j, Measurable (fun ω => (E ω m).b.x j)) (i j : ℕ) :
    Measurable (fun ω => (E ω m).grid i j) := by
  induction i generalizing j with
  | zero => simpa only [Boundary.grid_left] using hb j
  | succ i ih =>
    induction j with
    | zero => simpa only [Boundary.grid_bottom] using ha (i+1)
    | succ j hj =>
      simp only [Boundary.grid_step]
      have hx := (measure_reflect (n := n)).comp ((ih j).prodMk (hj.prodMk (ih (j+1))))
      simpa only [Function.comp_def] using hx

theorem field_measurable (m : ℕ) (ha : ∀ i, Measurable (fun ω => (E ω m).a.x i))
    (hb : ∀ j, Measurable (fun ω => (E ω m).b.x j)) :
    Measurable (fun ω => field (E ω) m) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro p
  let i := index m p.1
  let j := index m p.2
  have h := grid_measurable (E := E) m ha hb
  have hb' : ∀ (θ : ℝ) {f g : Ω → Vec n}, Measurable f → Measurable g →
      Measurable (fun ω => blend θ (f ω) (g ω)) :=
    fun θ _ _ hf hg => (hf.const_smul (1-θ)).fun_add (hg.const_smul θ)
  exact hb' (weight m p.2)
    (hb' (weight m p.1) (h i j) (h (i+1) j))
    (hb' (weight m p.1) (h i (j+1)) (h (i+1) (j+1)))

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Almost sure compact-open convergence gives weak convergence for
the full sequence of laws, including measurability of the limit. -/
theorem field_law (hc : ∀ᵐ ω ∂μ, Converges (E ω))
    (ha : ∀ m i, Measurable (fun ω => (E ω m).a.x i))
    (hb : ∀ m j, Measurable (fun ω => (E ω m).b.x j)) :
    TendstoInDistribution (fun m ω => field (E ω) m) atTop (fun ω => result (E ω))
      (fun _ => μ) μ := by
  have he : ∀ m, AEMeasurable (fun ω => field (E ω) m) μ :=
    fun m => (field_measurable (E := E) m (ha m) (hb m)).aemeasurable
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun m => field (E ω) m) atTop (𝓝 (result (E ω))) :=
    hc.mono fun _ h => h.compact_open
  exact tendstoInDistribution_of_ae_tendsto he (aemeasurable_of_tendsto_metrizable_ae' he ht) ht

/-- Every subsequential weak limit has the same law on continuous
fields, even when realized on a different probability space. -/
theorem unique_subsequence {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {V : Ω' → C(Quadrant,Vec n)}
    (h : TendstoInDistribution (fun m ω => field (E ω) m) atTop (fun ω => result (E ω))
      (fun _ => μ) μ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hv : TendstoInDistribution (fun m ω => field (E ω) (φ m)) atTop V (fun _ => μ) ν) :
    ν.map V = μ.map (fun ω => result (E ω)) := by
  exact tendstoInDistribution_unique _ hv
    ⟨fun i => h.forall_aemeasurable (φ i),h.aemeasurable_limit,h.tendsto.comp hφ⟩

end Dyadic
end Kpz.Profile.Sphere
