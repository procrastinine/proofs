module

public import Quench.Response.ResponseCluster

/-!
# When does an arbitrary response converge?

With compactness and propagation alone, local uniform convergence to
some continuous curve is equivalent to pointwise convergence on a dense
set. It is also equivalent to uniqueness of the odd part of the possible
spectral limits. The even part can vary freely within these hypotheses.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace Quench

variable {ι : Type*} {l l' : Filter ι} {ν : ι → Measure Lab} {N : ι → ℝ}
  {w : Lab → ℝ} {B b c V : ℝ} {μ σ : Measure Lab} {L : ℝ × ℝ → ℂ}

def SpectralCluster (ν : ι → Measure Lab) (l : Filter ι) (w : Lab → ℝ) (μ : Measure Lab) : Prop :=
  ∃ l' : Filter ι, l'.NeBot ∧ l' ≤ l ∧ WeightedLimit ν l' w μ

def UniqueOdd (ν : ι → Measure Lab) (l : Filter ι) (w : Lab → ℝ) : Prop :=
  ∀ μ σ, SpectralCluster ν l w μ → SpectralCluster ν l w σ →
    μ + σ.map Neg.neg = σ + μ.map Neg.neg

def DenseReadings (ν : ι → Measure Lab) (N : ι → ℝ) (l : Filter ι) : Prop :=
  Dense {y : ℝ × ℝ | ∃ z, Tendsto (fun i => latticeLoss (ν i) (N i) y) l (𝓝 z)}

theorem ResponseLimit.dense (h : ResponseLimit ν N l L) : DenseReadings ν N l :=
  fun y => subset_closure ⟨_,h.at y⟩

theorem TightFamily.cluster [l.NeBot] (hw : PositiveWeight w) (hi : ∀ i, Integrable w (ν i))
    (hk : TightFamily (fun i => tilt w (ν i) (hi i))) : ∃ μ, SpectralCluster ν l w μ := by
  obtain ⟨S,hS,hm⟩ := hk.compact
  have hit : ∀ᶠ i in l, tilt w (ν i) (hi i) ∈ S := .of_forall hm
  obtain ⟨τ,_,ht⟩ := hS.exists_mapClusterPt_of_frequently hit.frequently
  obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp ht
  exact ⟨untilt w τ,U,inferInstance,hU,hi,hw.untilt_integrable τ,
    by rw [hw.tilt_untilt];exact hu⟩

theorem TightFamily.response (hw : PositiveWeight w) (hi : ∀ i, Integrable w (ν i))
    (hk : TightFamily (fun i => tilt w (ν i) (hi i)))
    (hc : ∀ (l' : Filter ι) [l'.NeBot], l' ≤ l → ∀ μ, WeightedLimit ν l' w μ →
      ResponseLimit ν N l' L) : ResponseLimit ν N l L := by
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let P (i : ι) := ∀ y ∈ K, dist (L y) (latticeLoss (ν i) (N i) y) < ε
  change ∀ᶠ i in l, P i
  by_contra hn
  have hn' := frequently_iff_neBot.mp (not_eventually.mp hn)
  obtain ⟨μ,l',_,hl,hm⟩ := TightFamily.cluster (l := l ⊓ 𝓟 {i | ¬P i}) hw hi hk
  have hu := hc l' (hl.trans inf_le_left) μ hm
  have hp := Metric.tendstoUniformlyOn_iff.mp (hu K hK) ε hε
  have hn'' : ∀ᶠ i in l', ¬P i := le_principal_iff.mp (hl.trans inf_le_right)
  obtain ⟨i,h₁,h₂⟩ := (hp.and hn'').exists
  exact h₂ h₁

variable [∀ i, IsFiniteMeasure (ν i)]

theorem SpectralCluster.response (h : SpectralCluster ν l w μ)
    (hw : PositiveWeight w) (he : windowWeight ≤ w) (hn : SamplingScale ν N l)
    (ht : Tendsto N l atTop) (hp : ∀ i, Propagation (ν i) (N i) B b c V) :
    ∃ L : ℝ × ℝ → ℂ, WindowFormula μ V L ∧ Continuous L ∧ Integrable windowWeight μ ∧
      ∃ l' : Filter ι, l'.NeBot ∧ l' ≤ l ∧ ResponseLimit ν N l' L := by
  obtain ⟨l',_,hl,hm⟩ := h
  obtain ⟨L,hL⟩ := hm.formula hw he (hn.mono hl) (ht.mono_left hl) hp
  have hi := windowWeight_integrable hm.limiting he
  exact ⟨L,hL,hL.continuous hi,hi,l',inferInstance,hl,
    hm.readings hw he (hn.mono hl) (ht.mono_left hl) hp hL⟩

theorem DenseReadings.uniqueOdd (hd : DenseReadings ν N l)
    (hw : PositiveWeight w) (he : windowWeight ≤ w) (hn : SamplingScale ν N l)
    (ht : Tendsto N l atTop) (hp : ∀ i, Propagation (ν i) (N i) B b c V) :
    UniqueOdd ν l w := by
  intro μ σ hμ hσ
  obtain ⟨L,hL,hc,hi,l₁,_,hl,h₁⟩ := hμ.response hw he hn ht hp
  obtain ⟨G,hG,hc',hj,l₂,_,hl',h₂⟩ := hσ.response hw he hn ht hp
  obtain ⟨i,_⟩ := (eventually_true (f := l₁)).exists
  apply (hL.eq_iff hG (hp i).speed (hp i).speed hi hj).mp
  apply Continuous.ext_on hd hc hc'
  rintro y ⟨z,hz⟩
  exact (tendsto_nhds_unique (h₁.at y) (hz.mono_left hl)).trans
    (tendsto_nhds_unique (hz.mono_left hl') (h₂.at y))

theorem UniqueOdd.response [l.NeBot] (ho : UniqueOdd ν l w)
    (hw : PositiveWeight w) (he : windowWeight ≤ w) (hn : SamplingScale ν N l)
    (ht : Tendsto N l atTop) (hp : ∀ i, Propagation (ν i) (N i) B b c V)
    (hi : ∀ i, Integrable w (ν i)) (hk : TightFamily (fun i => tilt w (ν i) (hi i))) :
    ∃ L, Continuous L ∧ ResponseLimit ν N l L := by
  obtain ⟨μ,hμ⟩ := TightFamily.cluster (l := l) hw hi hk
  obtain ⟨L,hL,hc,hj,_⟩ := hμ.response hw he hn ht hp
  obtain ⟨i,_⟩ := (eventually_true (f := l)).exists
  refine ⟨L,hc,TightFamily.response hw hi hk ?_⟩
  intro l' _ hl σ hσ
  obtain ⟨G,hG⟩ := hσ.formula hw he (hn.mono hl) (ht.mono_left hl) hp
  have hEq := (hL.eq_iff hG (hp i).speed (hp i).speed hj
    (windowWeight_integrable hσ.limiting he)).mpr (ho μ σ hμ ⟨l',inferInstance,hl,hσ⟩)
  rw [hEq]
  exact hσ.readings hw he (hn.mono hl) (ht.mono_left hl) hp hG

theorem dense_response_iff [l.NeBot] (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V)
    (hi : ∀ i, Integrable w (ν i)) (hk : TightFamily (fun i => tilt w (ν i) (hi i))) :
    DenseReadings ν N l ↔ ∃ L, Continuous L ∧ ResponseLimit ν N l L :=
  ⟨fun hd => (hd.uniqueOdd hw he hn ht hp).response hw he hn ht hp hi hk,
    fun ⟨_,_,h⟩ => h.dense⟩

theorem odd_response_iff [l.NeBot] (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V)
    (hi : ∀ i, Integrable w (ν i)) (hk : TightFamily (fun i => tilt w (ν i) (hi i))) :
    UniqueOdd ν l w ↔ ∃ L, Continuous L ∧ ResponseLimit ν N l L :=
  ⟨fun ho => ho.response hw he hn ht hp hi hk,
    fun ⟨_,_,h⟩ => h.dense.uniqueOdd hw he hn ht hp⟩

theorem dense_response [l.NeBot] (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V)
    (hi : ∀ i, Integrable w (ν i)) (hk : TightFamily (fun i => tilt w (ν i) (hi i)))
    (hc : Continuous L)
    (hd : Dense {y : ℝ × ℝ | Tendsto (fun i => latticeLoss (ν i) (N i) y) l (𝓝 (L y))}) :
    ResponseLimit ν N l L := by
  have h : DenseReadings ν N l := Dense.mono (fun _ hy => ⟨_,hy⟩) hd
  obtain ⟨G,hG,hg⟩ := (dense_response_iff hw he hn ht hp hi hk).mp h
  rw [Continuous.ext_on hd hc hG (fun y hy => tendsto_nhds_unique hy (hg.at y))]
  exact hg

end Quench
end
