module

public import Quench.Response.EntireReadout

/-!
# Recovering the curve from accumulating momenta

At each of a dense set of positive times the measured momenta can
accumulate at just one finite point. Both the accumulation point and
the subset of momenta may vary with the time. In particular, the
reciprocals of the positive integers at positive rational times suffice.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

namespace Quench

def Determining (P : ℝ → ℝ → Prop) : Prop :=
  Ici 0 ⊆ closure {s : ℝ | 0 < s ∧ ∃ k : ℝ, ∃ᶠ κ in 𝓝[≠] k, P κ s}

def TimeReflection (L : ℝ × ℝ → ℂ) : Prop := ∀ κ s : ℝ, L (κ,-s) = conj (L (κ,s))

variable {P Q : ℝ → ℝ → Prop} {L G : ℝ × ℝ → ℂ}

theorem Determining.mono (h : Determining P) (hp : ∀ κ s, P κ s → Q κ s) : Determining Q := by
  apply h.trans
  apply closure_mono
  rintro s ⟨hs,k,hk⟩
  exact ⟨hs,k,hk.mono (fun p => hp p s)⟩

theorem Determining.grid (h : ∀ n : ℕ, ∀ s : ℚ, 0 < s → P (1/((n:ℝ)+1)) s) :
    Determining P := by
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall ?_⟩
    intro n
    exact (show 1/((n:ℝ)+1) ≠ 0 by positivity)
  unfold Determining
  rw [← closure_Ioi]
  apply closure_minimal _ isClosed_closure
  intro s hs
  have hd : s ∈ closure (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast s
  refine closure_mono ?_ (isOpen_Ioi.inter_closure ⟨hs,hd⟩)
  rintro _ ⟨hr,r,rfl⟩
  have hr' : (0:ℝ) < r := hr
  exact ⟨hr,0,ht.frequently (.of_forall fun n => h n r (by exact_mod_cast hr'))⟩

theorem Determining.ext (h : Determining (fun κ s => L (κ,s) = G (κ,s)))
    (hc : Continuous L) (hc' : Continuous G) (he : EntireMomentum L) (he' : EntireMomentum G)
    (hr : TimeReflection L) (hr' : TimeReflection G) : L = G := by
  let S := {s : ℝ | 0 < s ∧ ∃ k : ℝ, ∃ᶠ κ in 𝓝[≠] k, L (κ,s) = G (κ,s)}
  have hs (κ : ℝ) : EqOn (fun t => L (κ,t)) (fun t => G (κ,t)) S := by
    rintro t ⟨_,_,ht⟩
    exact he.unique he' ht _
  have hp (κ t : ℝ) (ht : 0 ≤ t) : L (κ,t) = G (κ,t) :=
    (hs κ).closure (hc.comp (continuous_const.prodMk continuous_id))
      (hc'.comp (continuous_const.prodMk continuous_id)) (h ht)
  ext1 ⟨κ,t⟩
  rcases le_total 0 t with ht|ht
  · exact hp κ t ht
  · simpa only [neg_neg] using (hr κ (-t)).trans
      ((congrArg conj (hp κ (-t) (neg_nonneg.mpr ht))).trans (hr' κ (-t)).symm)

variable {ι : Type*} {ν : ι → Measure Lab} {N : ι → ℝ} {l : Filter ι}
  {w : Lab → ℝ} {B b c V x γ A : ℝ}

theorem ResponseLimit.reflect [l.NeBot] (h : ResponseLimit ν N l L) : TimeReflection L := by
  intro κ s
  refine tendsto_nhds_unique (h.at (κ,-s)) ?_
  simpa only [Function.comp_def,latticeLoss_neg_time] using (continuous_conj.tendsto _).comp
    (h.at (κ,s))

theorem energy_reflection (x γ A : ℝ) :
    TimeReflection (fun y => A * energyCurve x γ y.1 y.2) :=
  fun κ s => by simp only [energyCurve_reflect,map_mul,conj_ofReal]

variable [∀ i, IsFiniteMeasure (ν i)]

theorem unique_odd_of_sparse (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V)
    (hd : Determining (fun κ s => ∃ z, Tendsto (fun i => latticeLoss (ν i) (N i) (κ,s)) l (𝓝 z))) :
    UniqueOdd ν l w := by
  intro μ σ hμ hσ
  obtain ⟨F,hF,hc,hi,l₁,_,hl,h₁⟩ := hμ.response hw he hn ht hp
  obtain ⟨G,hG,hc',hj,l₂,_,hl',h₂⟩ := hσ.response hw he hn ht hp
  obtain ⟨i,_⟩ := (eventually_true (f := l₁)).exists
  apply (hF.eq_iff hG (hp i).speed (hp i).speed hi hj).mp
  refine Determining.ext (hd.mono ?_) hc hc' (hF.entire hi) (hG.entire hj) h₁.reflect h₂.reflect
  rintro κ s ⟨z,hz⟩
  exact (tendsto_nhds_unique (h₁.at _) (hz.mono_left hl)).trans
    (tendsto_nhds_unique (hz.mono_left hl') (h₂.at _))

theorem sparse_response_iff [l.NeBot] (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V) (hi : ∀ i, Integrable w (ν i))
    (hk : TightFamily (fun i => tilt w (ν i) (hi i))) :
    Determining (fun κ s => ∃ z, Tendsto (fun i => latticeLoss (ν i) (N i) (κ,s)) l (𝓝 z)) ↔
      ∃ F, Continuous F ∧ ResponseLimit ν N l F := by
  constructor
  · intro hd
    exact (unique_odd_of_sparse hw he hn ht hp hd).response hw he hn ht hp hi hk
  · rintro ⟨F,_,hF⟩
    exact Determining.grid fun _ _ _ => ⟨_,hF.at _⟩

theorem sparse_response (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V) (hi : ∀ i, Integrable w (ν i))
    (hk : TightFamily (fun i => tilt w (ν i) (hi i)))
    (hc : Continuous L) (ha : EntireMomentum L) (hr : TimeReflection L)
    (hd : Determining (fun κ s => Tendsto (fun i => latticeLoss (ν i) (N i) (κ,s)) l
      (𝓝 (L (κ,s))))) : ResponseLimit ν N l L := by
  refine TightFamily.response hw hi hk ?_
  intro l' _ hl μ hm
  obtain ⟨G,hG⟩ := hm.formula hw he (hn.mono hl) (ht.mono_left hl) hp
  have hg := hm.readings hw he (hn.mono hl) (ht.mono_left hl) hp hG
  have hj := windowWeight_integrable hm.limiting he
  have hu : L = G := Determining.ext (hd.mono (fun κ s hk => tendsto_nhds_unique
    (hk.mono_left hl) (hg.at _))) hc (hG.continuous hj) ha (hG.entire hj) hr hg.reflect
  rwa [hu]

theorem sparse_quench_iff (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V) (hi : ∀ i, Integrable w (ν i))
    (hk : TightFamily (fun i => tilt w (ν i) (hi i)))
    (hγ : |γ| ≤ 1) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A) :
    Determining (Observed ν N l x γ A) ↔ QuenchLimit ν N l x γ A := by
  have hf := continuum_formula hγ hx hx' hA
  have hj := continuum_window hγ hx hx' A
  rw [← energy_response_iff hx hx']
  exact ⟨fun hd => sparse_response hw he hn ht hp hi hk (hf.continuous hj) (hf.entire hj)
    (energy_reflection _ _ _) hd,fun h => Determining.grid fun _ _ _ => h.at _⟩

end Quench
end
