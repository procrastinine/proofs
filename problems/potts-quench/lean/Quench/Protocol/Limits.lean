module

public import Quench.Protocol.Difference

/-!
# Convergence of one sequence and agreement of two

The product of a filter with itself tests the Cauchy property.
It gives a direct transition from comparison of varying pairs of
systems to existence of limits for one sequence.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι α X : Type*} {l : Filter ι} {W V : ι → Marks α} {U T : Majorant}
    {P Q : PulseFamily ι α} {L : ℝ}

def HasLimit (l : Filter ι) (f : ι → ℂ) := ∃ z, Tendsto f l (𝓝 z)

theorem hasLimit_iff [l.NeBot] {f : ι → ℂ} :
    HasLimit l f ↔ Tendsto (fun p => f p.1 - f p.2) (l ×ˢ l) (𝓝 0) := by
  rw [HasLimit,← cauchy_map_iff_exists_tendsto,IsUniformAddGroup.cauchy_map_iff_tendsto]
  exact and_iff_right inferInstance

theorem Stable.limits [TopologicalSpace X] [l.NeBot] {F : ι → X → ℂ}
    (h : Stable l F) (hf : ∀ x, HasLimit l (fun i => F i x)) :
    ∃ f : X → ℂ, Continuous f ∧ TendstoLocallyUniformly F f l := by
  choose f ht using hf
  have hh (x : X) (ε : ℝ) (hε : 0 < ε) :
      ∃ V ∈ 𝓝 x, (∀ y ∈ V, ‖f y - f x‖ ≤ ε) ∧
        ∀ᶠ i in l, ∀ y ∈ V, ‖F i y - F i x‖ ≤ ε := by
    obtain ⟨V,hV,hv⟩ := h x ε hε
    exact ⟨V,hV,fun y hy => le_of_tendsto ((ht y).sub (ht x)).norm
      (hv.mono fun _ hi => hi y hy),hv⟩
  refine ⟨f,continuous_iff_continuousAt.mpr (fun x => Metric.tendsto_nhds.mpr ?_),
    Metric.tendstoLocallyUniformly_iff.mpr ?_⟩
  · intro ε hε
    obtain ⟨V,hV,hv,_⟩ := hh x _ (half_pos hε)
    filter_upwards [hV] with y hy
    rw [dist_eq_norm]
    exact (hv y hy).trans_lt (half_lt_self hε)
  intro ε hε x
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨V,hV,hv,hF⟩ := hh x _ hp
  refine ⟨V,hV,?_⟩
  filter_upwards [hF,Metric.tendsto_nhds.mp (ht x) _ hp] with i hi hx
  intro y hy
  have h1 : dist (f y) (f x) ≤ ε/3 := by rw [dist_eq_norm]; exact hv _ hy
  have h2 : dist (F i x) (F i y) ≤ ε/3 := by rw [dist_comm,dist_eq_norm]; exact hi _ hy
  exact (dist_triangle _ (f x) _).trans_lt (by
    linarith [dist_triangle (f x) (F i x) (F i y),dist_comm (f x) (F i x)])

def WordLimits (l : Filter ι) (W : ι → Marks α) :=
  ∀ m a x, Ordered x → HasLimit l (fun i => W i m a x)

def PulseLimits (l : Filter ι) (P : PulseFamily ι α) (L : ℝ) :=
  ∀ m a A, ∀ t ∈ Ioo (0:ℝ) L, HasLimit l (fun i => P m a A i t)

def StableRays (l : Filter ι) (P : PulseFamily ι α) :=
  ∀ m a A, Stable l (realRay (P m a A))

def pairs (W : ι → Marks α) (p : ι × ι) := W p.1 - W p.2

def pulsePairs (P : PulseFamily ι α) := relabel P (Prod.fst : ι × ι → ι) - relabel P Prod.snd

theorem wordLimits_iff [l.NeBot] : WordLimits l W ↔ Words (l ×ˢ l) (pairs W) :=
  ⟨fun h _ _ _ hx => hasLimit_iff.mp (h _ _ _ hx),fun h _ _ _ hx => hasLimit_iff.mpr (h _ _ _ hx)⟩

theorem pulseLimits_iff [l.NeBot] :
    PulseLimits l P L ↔ PulseWindow (l ×ˢ l) (pulsePairs P) L :=
  ⟨fun h _ _ _ _ ht => hasLimit_iff.mp (h _ _ _ _ ht),
    fun h _ _ _ _ ht => hasLimit_iff.mpr (h _ _ _ _ ht)⟩

theorem StableWords.pairs (hs : StableWords l W) : StableWords (l ×ˢ l) (pairs W) :=
  (hs.map tendsto_fst).sub (hs.map tendsto_snd)

theorem StableRays.pairs (hs : StableRays l P) : StableRays (l ×ˢ l) (pulsePairs P) :=
  fun m a A => ((hs m a A).map tendsto_fst).sub ((hs m a A).map tendsto_snd)

theorem Dominated.pairs (h : Dominated W U) : Dominated (pairs W) (U+U) :=
  (h.map Prod.fst).sub (h.map Prod.snd)

variable [Fintype α]

theorem PulseRays.pairs (hp : PulseRays l W P) (h : Dominated W U) :
    PulseRays (l ×ˢ l) (pairs W) (pulsePairs P) :=
  (hp.map tendsto_fst).sub (hp.map tendsto_snd) (h.map _) (h.map _)

variable [l.NeBot] [l.IsCountablyGenerated]

theorem PulseRays.limits_iff (hp : PulseRays l W P) (hd : Dominated W U)
    (hs : StableWords l W) (hr : StableRays l P) (hL : 0 < L) :
    PulseLimits l P L ↔ WordLimits l W := by
  rw [pulseLimits_iff,wordLimits_iff]
  exact (hp.pairs hd).criterion hd.pairs hs.pairs hr.pairs hL

theorem PulseRays.comparison (hp : PulseRays l W P) (hq : PulseRays l V Q)
    (hw : Dominated W U) (hv : Dominated V T)
    (hs : StableWords l W) (ht : StableWords l V)
    (hr : StableRays l P) (hu : StableRays l Q) (hL : 0 < L) :
    PulseWindow l (P-Q) L ↔ Words l (fun i => W i - V i) :=
  (hp.sub hq hw hv).criterion (hw.sub hv) (hs.sub ht)
    (fun m a A => (hr m a A).sub (hu m a A)) hL

theorem WordLimits.partition {c : Profile α} {R : ℝ} (hw : WordLimits l W)
    (hd : Dominated W U) (hc : BoundedField c R) :
    HasLimit l (fun i => partition (W i) c) := by
  rw [hasLimit_iff]
  exact ((wordLimits_iff.mp hw).partition hd.pairs hc).congr fun p =>
    (hd.map Prod.fst).partition_sub (hd.map Prod.snd) hc p

end Quench.Protocol
end
