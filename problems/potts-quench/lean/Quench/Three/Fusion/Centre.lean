module

public import Quench.Three.Fusion.Values
public import Quench.Three.Fusion.LogLimit

/-!
# Logarithms at a fixed positive height

At either root of the plateau equation, the real part stays away
from zero. The choice of logarithm for the two fused fields is
therefore analytic throughout a neighborhood of the segment, for
all sufficiently large rings in the convergent family.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Inversion Contour

variable {n : ℕ} {t z c : ℂ} {β : Bulk ell}

theorem Frame.centre_log {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z) (h : (f z).re ≠ 0) :
    LogAt (fun w => -f w) (fun w => centreLog (f w)) z := by
  have ht := continuous_re.continuousAt.tendsto.comp hf.continuousAt.tendsto
  rcases h.lt_or_gt with h₁ | h₁
  · have hl := LogAt.principal hf.neg (Or.inl (by simpa : 0 < (-f z).re))
    have he : (fun w => centreLog (f w)) =ᶠ[𝓝 z] (fun w => log (-f w)) := by
      filter_upwards [ht.eventually (gt_mem_nhds h₁)] with w hw
      exact ite_eq_right (not_lt.mpr (le_of_lt hw))
    refine ⟨hl.analytic.congr he.symm,?_⟩
    filter_upwards [he,hl.lifts] with w he hw
    exact (congrArg exp he).trans hw
  have hl := negativeLog_lifts hf (Or.inl h₁)
  have he : (fun w => centreLog (f w)) =ᶠ[𝓝 z] (fun w => negativeLog (f w)) := by
    filter_upwards [ht.eventually (lt_mem_nhds h₁)] with w hw
    exact ite_eq_left hw
  refine ⟨hl.analytic.congr he.symm,?_⟩
  filter_upwards [he,hl.lifts] with w he hw
  exact (congrArg exp he).trans hw

theorem Frame.centre_continuous (h : c.re ≠ 0) : ContinuousAt centreLog c :=
  (centre_log (f := id) analyticAt_id h).analytic.continuousAt

def Level.centre (L : Level n) (β : Bulk ell) : Frame :=
  ⟨driveLog n,fun t => log (L.B β t),fun t => Frame.centreLog (L.z t),
    fun t => Frame.centreLog (L.w t)⟩

theorem Level.centre_reads (L : Level n) (ht : t ∈ fullSegment I)
    (hb : L.B β t ∈ slitPlane) (hz : (L.z t).re ≠ 0) (hw : (L.w t).re ≠ 0) :
    (L.centre β).Reads L β t := by
  have hr : |t.re| ≤ 1/2 := Frame.in_strip ht
  exact ⟨driveLog_lifts (by rw [segment_im ht]; norm_num),
    LogAt.principal (L.B_analytic β hr) hb,
    Frame.centre_log (L.z_analytic (by linarith)) hz,
    Frame.centre_log (L.w_analytic (by linarith)) hw⟩

variable {ι κ : Type*} {l : Filter ι} {N : ι → ℕ} {L : ∀ i, Level (N i)}
  {F : ι → ℂ → ℂ} {K : Set ℂ} {Y : ι → ℝ}

theorem compact_limit (hK : IsCompact K)
    (h : ∀ t ∈ K, Tendsto (fun x : ι × ℂ => F x.1 x.2) (l ×ˢ 𝓝[K] t) (𝓝 c)) :
    TendstoUniformlyOn F (fun _ => c) l K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun t ht =>
      Uniform.tendsto_nhds_right.mp (h t ht))

theorem compact_event {V : Set ℂ} (hK : IsCompact K) (hv : V ∈ 𝓝 c)
    (h : ∀ t ∈ K, Tendsto (fun x : ι × ℂ => F x.1 x.2) (l ×ˢ 𝓝[K] t) (𝓝 c)) :
    ∀ᶠ i in l, ∀ z ∈ K, F i z ∈ V := by
  have hu := compact_limit hK h
  rw [tendstoUniformlyOn_iff_tendsto] at hu
  have ht : Tendsto (fun x : ι × ℂ => F x.1 x.2) (l ×ˢ 𝓟 K) (𝓝 c) :=
    Uniform.tendsto_nhds_right.mpr hu
  exact eventually_prod_principal_iff.mp (ht.eventually hv)

theorem Limits.comp {C Z : ℂ → ℂ} (u : Limits β l L C Z) {l' : Filter κ} {s : κ → ι}
    (hs : Tendsto s l' l) : Limits β l' (N := N ∘ s) (fun i => L (s i)) C Z :=
  ⟨fun t ht => (u.crossed t ht).comp hs,fun t ht => (u.shifted t ht).comp hs⟩

namespace Limits

variable [l.NeBot] (u : Limits β l L (fun _ => c) (fun _ => c))

include u

theorem plateau_eq : c^2 = 1+c := by rw [sq]; exact u.product 0 (by norm_num [window])

theorem re_nonzero : c.re ≠ 0 := by
  rcases golden_values u.plateau_eq with rfl | rfl
  · exact Real.goldenRatio_pos.ne'
  exact Real.goldenConj_neg.ne

theorem plateau_left : (-c).re < 1 := by
  rcases golden_values u.plateau_eq with rfl | rfl
  · rw [neg_re,ofReal_re]; linarith [Real.goldenRatio_pos]
  rw [neg_re,ofReal_re]
  linarith [Real.neg_one_lt_goldenConj]

theorem centre_along (h : Regime β l L Y) :
    ∀ᶠ i in l, ((L i).centre β).Along (L i) β I := by
  have hc : IsCompact (fullSegment I) := HarmonicBox.compact
  have hv : {z : ℂ | z.re ≠ 0} ∈ 𝓝 c :=
    continuous_re.continuousAt.eventually_ne u.re_nonzero
  have hb := compact_event (F := fun i => (L i).B β) (l := l) hc
    (isOpen_slitPlane.mem_nhds one_mem_slitPlane) (fun t ht =>
      (h.comp tendsto_fst).B_closed.tendsto_comp continuousWithinAt_const (Frame.in_strip ht)
        (tendsto_snd.mono_right (nhdsWithin_mono _ fun _ hw => Frame.in_strip hw)))
  have hz := compact_event (F := fun i => (L i).z) (l := l) hc hv (fun t ht => by
    have hx : |t.re| ≤ 1/2 := Frame.in_strip ht
    have : (𝓝[fullSegment I] t).NeBot := nhdsWithin_neBot_of_mem ht
    exact moving_constant ((u.comp tendsto_fst).z_locally (h.comp tendsto_fst)) (by linarith)
      (tendsto_snd.mono_right nhdsWithin_le_nhds))
  have hw := compact_event (F := fun i => (L i).w) (l := l) hc hv (fun t ht => by
    have hx : |t.re| ≤ 1/2 := Frame.in_strip ht
    have : (𝓝[fullSegment I] t).NeBot := nhdsWithin_neBot_of_mem ht
    exact (u.comp tendsto_fst).W_moving (h.comp tendsto_fst) (by linarith)
      (tendsto_snd.mono_right nhdsWithin_le_nhds))
  filter_upwards [hb,hz,hw] with i hb hz hw
  exact ⟨fun z ht => (L i).centre_reads ht (hb z ht) (hz z ht) (hw z ht),
    driveLog_balance _ _⟩

end Limits

end Quench.Potts.Three.Spectral
end
