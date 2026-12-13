module

public import Quench.Three.Fusion.Limits
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The two plateau values at low energy

Every finer ultrafilter fixes one value on both strips. Along a
sequence, compactness at a single interior point therefore selects
a subsequence with simultaneous locally uniform convergence.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Real Inversion Set Metric

variable {ι : Type*} {β : Bulk ell} {l : Filter ι} {N : ι → ℕ}
  {L : ∀ i, Level (N i)} {Y : ι → ℝ}

theorem golden_values {c : ℂ} (hc : c^2 = 1+c) :
    c = (goldenRatio : ℂ) ∨ c = (goldenConj : ℂ) := by
  have hs : (goldenRatio : ℂ) + goldenConj = 1 := by
    rw [← Complex.ofReal_add,goldenRatio_add_goldenConj,Complex.ofReal_one]
  have hp : (goldenRatio : ℂ) * goldenConj = -1 := by
    rw [← Complex.ofReal_mul,goldenRatio_mul_goldenConj,Complex.ofReal_neg,Complex.ofReal_one]
  have he : (c - goldenRatio) * (c - goldenConj) = 0 := by
    linear_combination hc - c * hs + hp
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp sub_eq_zero.mp

namespace Regime

variable (h : Regime β l L Y)

include h

theorem ultralimit (p : Ultrafilter ι) (hp : (p : Filter ι) ≤ l) :
    ∃ c : ℂ, c^2 = 1+c ∧ Limits β p L (fun _ => c) (fun _ => c) := by
  have hu := h.mono hp
  obtain ⟨C,hC⟩ := hu.C_normal.exists_limit
  obtain ⟨Z,hZ⟩ := hu.z_normal.exists_limit
  obtain ⟨c,he,hc,hz⟩ := (Limits.constant ⟨hC,hZ⟩ hu)
  refine ⟨c,he,?_,?_⟩
  · intro t ht
    exact (show C t = c from hc ht) ▸ hC t ht
  intro t ht
  exact (show Z t = c from hz ht) ▸ hZ t ht

theorem from_centre {c : ℂ} (hc : Tendsto (fun i => (L i).C β 0) l (𝓝 c)) :
    Limits β l L (fun _ => c) (fun _ => c) := by
  have he (p : Ultrafilter ι) (hp : (p : Filter ι) ≤ l) :
      Limits β p L (fun _ => c) (fun _ => c) := by
    obtain ⟨d,-,hd⟩ := h.ultralimit p hp
    have hdc : d = c := tendsto_nhds_unique (hd.crossed 0 (by norm_num [window]))
      (hc.mono_left hp)
    rwa [← hdc]
  constructor
  · intro t ht
    rw [tendsto_iff_ultrafilter]
    exact fun p hp => (he p hp).crossed t ht
  intro t ht
  rw [tendsto_iff_ultrafilter]
  exact fun p hp => (he p hp).shifted t ht

theorem centre_convergence [l.NeBot] {c : ℂ}
    (hc : Tendsto (fun i => (L i).C β 0) l (𝓝 c)) :
    (c = (goldenRatio : ℂ) ∨ c = (goldenConj : ℂ)) ∧
    TendstoLocallyUniformlyOn (fun i => (L i).C β) (fun _ => c) l (window 2) ∧
    TendstoLocallyUniformlyOn (fun i => (L i).z) (fun _ => c) l (window (3/2)) := by
  have hu := h.from_centre hc
  have he : c*c = 1+c := hu.product 0 (by norm_num [window])
  exact ⟨golden_values (by rw [sq,he]),hu.C_locally h,hu.z_locally h⟩

end Regime

theorem Regime.subsequence {N : ℕ → ℕ} {L : ∀ i, Level (N i)} {Y : ℕ → ℝ}
    (h : Regime β atTop L Y) :
    ∃ (s : ℕ → ℕ) (c : ℂ), StrictMono s ∧
      (c = (goldenRatio : ℂ) ∨ c = (goldenConj : ℂ)) ∧
      TendstoLocallyUniformlyOn (fun i => (L (s i)).C β) (fun _ => c) atTop (window 2) ∧
      TendstoLocallyUniformlyOn (fun i => (L (s i)).z) (fun _ => c) atTop (window (3/2)) := by
  have hb : ∀ᶠ i in atTop, (L i).C β 0 ∈ closedBall 0 (√3) := by
    filter_upwards [h.positive] with i hn
    rw [mem_closedBall, dist_zero_right]
    exact (L i).C_bound β hn (by norm_num [strip])
  obtain ⟨c,-,s,hs,hc⟩ := (isCompact_closedBall _ _).tendsto_subseq' hb.frequently
  exact ⟨s,c,hs,(h.comp hs.tendsto_atTop).centre_convergence hc⟩


end Quench.Potts.Three.Spectral
end
