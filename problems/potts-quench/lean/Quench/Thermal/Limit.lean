module

public import Quench.Thermal.Compact

/-!
# A criterion for thermal quench convergence at moving momenta

The spectra can depend arbitrarily on momentum, with no continuity
assumption at finite scale. For a continuous target, convergence of
the integer harmonics along each convergent sequence of momenta is
equivalent to locally uniform convergence in both momentum and time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace Quench.Thermal

def LocallyUniform {X : Type*} [TopologicalSpace X] (G : ℕ → X → ℝ) (F : X → ℝ) : Prop :=
  ∀ K : Set X, IsCompact K → TendstoUniformlyOn G F atTop K

theorem locallyUniform_iff {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [Nonempty X] {G : ℕ → X → ℝ} {F : X → ℝ} (hf : Continuous F) :
    LocallyUniform G F ↔ ∀ (x : ℕ → X) (a), Tendsto x atTop (𝓝 a) →
      Tendsto (fun i => G i (x i)) atTop (𝓝 (F a)) := by
  classical
  constructor
  · intro h x a hx
    have hu := h _ hx.isCompact_insert_range
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε/2) (half_pos hε),
      Metric.tendsto_nhds.mp ((hf.tendsto a).comp hx) (ε/2) (half_pos hε)] with i hi hj
    refine (dist_triangle _ (F (x i)) _).trans_lt ?_
    rw [dist_comm (G i (x i))]
    exact (add_lt_add (hi (x i) (mem_insert_of_mem _ (mem_range_self _))) hj).trans_eq (add_halves _)
  intro h K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  have hh : ∃ᶠ i in atTop, ∃ a ∈ K, ε ≤ dist (F a) (G i a) := by
    simpa only [not_forall,not_lt,exists_prop] using not_eventually.mp hn
  obtain ⟨φ,hφ,hb⟩ := exists_seq_forall_of_frequently hh
  let bad (i) := ∃ a ∈ K, ε ≤ dist (F a) (G i a)
  choose! x hx using (fun i => (id : bad i → ∃ a ∈ K, ε ≤ dist (F a) (G i a)))
  obtain ⟨a,_,ψ,hψ,hs⟩ := hK.tendsto_subseq (x := x ∘ φ) fun i => (hx (φ i) (hb i)).1
  let σ := φ ∘ ψ
  let y (i : ℕ) := if i ∈ range σ then x i else a
  have hy : Tendsto y atTop (𝓝 a) := by
    intro s hs'
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually hs')
    obtain ⟨M,hM⟩ := ((finite_Iio N).image σ).bddAbove
    change ∀ᶠ i in atTop, y i ∈ s
    filter_upwards [eventually_gt_atTop M] with i hi
    by_cases h : i ∈ range σ
    · rw [show y i = x i by simp only [y,ite_eq_left h]]
      obtain ⟨n,rfl⟩ := h
      exact hN n (le_of_not_gt fun hn => hi.not_ge (hM (mem_image_of_mem _ hn)))
    · simpa only [y,ite_eq_right h] using mem_of_mem_nhds hs'
  have ht := (hf.tendsto _ |>.comp hy).dist (h y a hy)
  rw [dist_self] at ht
  obtain ⟨i,hi⟩ := ((ht.comp (hφ.comp hψ.tendsto_atTop)).eventually (gt_mem_nhds hε)).exists
  change dist (F (y (σ i))) (G (σ i) (y (σ i))) < ε at hi
  rw [show y (σ i) = x (σ i) by simp [y]] at hi
  exact hi.not_ge (hx (σ i) (hb (ψ i))).2

theorem harmonic_limit_iff {μ : ℕ → FiniteMeasure ℝ} {f : ℝ → ℝ} (hf : Trace f) :
    HarmonicLimit μ f ↔ LocallyUniform (fun i => cosine (μ i)) f := by
  rw [locallyUniform_iff hf.continuous]
  exact ⟨fun h _ _ ht => h.moving hf ht,
    fun h => harmonicLimit_of_pointwise fun t => h (fun _ => t) t tendsto_const_nhds⟩

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [Nonempty X]
    {μ : ℕ → X → FiniteMeasure ℝ} {F : X × ℝ → ℝ}

/-- The mode space may have several coordinates. -/
def ModeLimit (μ : ℕ → X → FiniteMeasure ℝ) (F : X × ℝ → ℝ) : Prop :=
  ∀ (k : ℕ → X) (κ : X), Tendsto k atTop (𝓝 κ) →
    HarmonicLimit (fun i => μ i (k i)) (fun t => F (κ,t))

theorem mode_limit_iff (hc : Continuous F) (hf : ∀ κ, Trace (fun t => F (κ,t))) :
    ModeLimit μ F ↔ LocallyUniform (fun i y => cosine (μ i y.1) y.2) F := by
  rw [locallyUniform_iff hc]
  constructor
  · intro h y a hy
    exact (h _ _ (continuous_fst.continuousAt.tendsto.comp hy)).moving (hf a.1)
      (continuous_snd.continuousAt.tendsto.comp hy)
  · intro h k κ hk
    apply harmonicLimit_of_pointwise
    intro t
    exact h _ _ (hk.prodMk_nhds (tendsto_const_nhds (x := t)))

end Quench.Thermal
end
