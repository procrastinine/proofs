module

public import Quench.Protocol.Mesh

/-!
# Uniformity over bounded-variation drives

Any response with a common modulus in integrated drive distance
inherits its uniform limit from the experiments on fixed meshes.
The number of intervals may grow without a prescribed rate. The
same argument compares two systems without individual limits.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory Metric
open scoped ENNReal

variable {ι κ X E : Type*} {l : Filter ι} {d : Filter κ} {g : κ → ι}
    [NormedAddCommGroup E] {f : ℝ → E} {T R V : ℝ}
    {A B : ι → (ℝ → E) → ℂ}

def drives (E : Type*) [NormedAddCommGroup E] (T R V : ℝ) : Set (ℝ → E) :=
  {f | (∀ t ∈ Icc (0:ℝ) T, ‖f t‖ ≤ R) ∧ eVariationOn f (Icc 0 T) ≤ ENNReal.ofReal V}

def DriveStable (l : Filter ι) (A : ι → (ℝ → E) → ℂ) (T R V : ℝ) :=
  ∀ ε > 0, ∃ δ > (0:ℝ), ∀ᶠ i in l, ∀ f ∈ drives E T R V, ∀ g ∈ drives E T R V,
    driveDistance T f g ≤ δ → ‖A i f - A i g‖ ≤ ε

theorem samples_bounded (hf : f ∈ drives E T R V) (hT : 0 < T) (hr : 0 ≤ R) (N : ℕ) :
    samples T N f ∈ closedBall 0 R := by
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr]
  exact fun j => hf.1 _ (node_mem hT j.isLt.le)

theorem sampled_admissible (hf : f ∈ drives E T R V) (hT : 0 < T) (N : ℕ) :
    sampled T N f ∈ drives E T R V :=
  ⟨fun t _ => hf.1 _ (node_mem hT (meshIndex T N t).isLt.le),
    (sampled_variation hT N f).trans hf.2⟩

theorem sampled_close (hf : f ∈ drives E T R V) (hT : 0 < T) (hv : 0 ≤ V) (N : ℕ) :
    driveDistance T f (sampled T N f) ≤ V * width T N := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf.2
  rw [ENNReal.toReal_ofReal hv] at h
  exact (driveDistance_sampled hT N (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf.2)).trans
    (mul_le_mul_of_nonneg_right h (width_pos hT N).le)

theorem width_limit (T : ℝ) : Tendsto (width T) atTop (𝓝 0) :=
  (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (a := (n:ℝ))
    (show 0 ≤ (1:ℝ) by norm_num)) tendsto_natCast_atTop_atTop).const_div_atTop _

theorem DriveStable.map (ha : DriveStable l A T R V) (hg : Tendsto g d l) :
    DriveStable d (fun i => A (g i)) T R V := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := ha ε hε
  exact ⟨δ,hδ,hg.eventually hd⟩

theorem DriveStable.sub (ha : DriveStable l A T R V) (hb : DriveStable l B T R V) :
    DriveStable l (fun i f => A i f - B i f) T R V := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := ha _ (half_pos hε)
  obtain ⟨r,hr,hs⟩ := hb _ (half_pos hε)
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  filter_upwards [hd,hs] with i hi hj
  intro f hf g hg h
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (hi f hf g hg (h.trans (min_le_left _ _)))
    (hj f hf g hg (h.trans (min_le_right _ _)))).trans_eq (add_halves _))

theorem local_pairs [TopologicalSpace X] {F : ι → X → ℂ} {u : X → ℂ}
    (h : TendstoLocallyUniformly F u l) :
    TendstoLocallyUniformly (fun p x => F p.1 x - F p.2 x) (fun _ => 0) (l ×ˢ l) := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε x
  obtain ⟨s,hs,ht⟩ := Metric.tendstoLocallyUniformly_iff.mp h _ (half_pos hε) x
  refine ⟨s,hs,(ht.prod_mk ht).mono fun p hp y hy => ?_⟩
  rw [dist_zero_left,← dist_eq_norm]
  exact (dist_triangle_left _ _ _).trans_lt
    ((add_lt_add (hp.1 y hy) (hp.2 y hy)).trans_eq (add_halves _))

theorem uniform_pairs [l.NeBot] {F : ι → X → ℂ} {s : Set X}
    (h : TendstoUniformlyOn (fun p x => F p.1 x - F p.2 x) (fun _ => 0) (l ×ˢ l) s) :
    ∃ u, TendstoUniformlyOn F u l s := by
  have hc : UniformCauchySeqOn F l s := by
    intro U hU
    obtain ⟨ε,hε,he⟩ := Metric.mem_uniformity_dist.mp hU
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with p hp
    intro x hx
    have hh := hp x hx
    rw [dist_zero_left,← dist_eq_norm] at hh
    exact he hh
  exact ⟨fun x => l.limUnder fun i => F i x,hc.tendstoUniformlyOn_of_tendsto
    (fun _ hx => tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (hc.cauchy_map hx)))⟩

variable [ProperSpace E]

theorem DriveStable.transfer (ha : DriveStable l A T R V) (hT : 0 < T)
    (hr : 0 ≤ R) (hv : 0 ≤ V)
    (h : ∀ N, TendstoLocallyUniformly (fun i u => A i (steps T N u)) (fun _ => 0) l) :
    TendstoUniformlyOn A (fun _ => 0) l (drives E T R V) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := ha _ (half_pos hε)
  obtain ⟨N,hN⟩ := (((width_limit T).const_mul V).eventually_lt_const
    (show V*0 < δ by simpa)).exists
  have hs := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall 0 R)).mp (h N).tendstoLocallyUniformlyOn
  filter_upwards [hd,Metric.tendstoUniformlyOn_iff.mp hs _ (half_pos hε)] with i hi hj
  intro f hf
  have hb := hj _ (samples_bounded hf hT hr N)
  have he := hi _ hf _ (sampled_admissible hf hT N) ((sampled_close hf hT hv N).trans hN.le)
  rw [dist_zero_left] at hb ⊢
  exact (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add_of_le_of_lt he hb).trans_eq
    (add_halves _))

theorem DriveStable.compare (ha : DriveStable l A T R V) (hb : DriveStable l B T R V)
    (hT : 0 < T) (hr : 0 ≤ R) (hv : 0 ≤ V)
    (h : ∀ N, TendstoLocallyUniformly
      (fun i u => A i (steps T N u) - B i (steps T N u)) (fun _ => 0) l) :
    TendstoUniformlyOn (fun i f => A i f - B i f) (fun _ => 0) l (drives E T R V) :=
  (ha.sub hb).transfer hT hr hv h

theorem DriveStable.limits [l.NeBot] (ha : DriveStable l A T R V)
    (hT : 0 < T) (hr : 0 ≤ R) (hv : 0 ≤ V)
    (h : ∀ N, ∃ g, TendstoLocallyUniformly (fun i u => A i (steps T N u)) g l) :
    ∃ f, TendstoUniformlyOn A f l (drives E T R V) := by
  apply uniform_pairs
  exact (ha.map tendsto_fst).compare (ha.map tendsto_snd) hT hr hv
    (fun N => local_pairs (h N).choose_spec)

end Quench.Protocol
end
