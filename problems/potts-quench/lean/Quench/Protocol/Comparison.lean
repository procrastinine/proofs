module

public import Quench.Protocol.Interior

/-!
# From imaginary-time intervals to real pulses and back

A stable family has a common local modulus on each tail. At a
changed preparation one may approximate the real readings by a
different holomorphic family at each accuracy. Agreement on its
imaginary slice suffices even if its tube width tends to zero.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι X : Type*} {l : Filter ι} [TopologicalSpace X] {A D : ι → X → ℂ}

def Stable (l : Filter ι) (A : ι → X → ℂ) : Prop :=
  ∀ x : X, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ V, ‖A i y - A i x‖ ≤ ε

def Vanishes (l : Filter ι) (A : ι → X → ℂ) :=
  ∀ x : X, Tendsto (fun i => A i x) l (𝓝 0)

theorem Stable.sub (ha : Stable l A) (hd : Stable l D) :
    Stable l (fun i x => A i x - D i x) := by
  intro x ε hε
  obtain ⟨V,hV,hv⟩ := ha x _ (half_pos hε)
  obtain ⟨W,hW,hw⟩ := hd x _ (half_pos hε)
  refine ⟨V ∩ W,inter_mem hV hW,?_⟩
  filter_upwards [hv,hw] with i hi hj
  intro y hy
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (hi y hy.1) (hj y hy.2)).trans_eq (add_halves _))

theorem Stable.comp {Y : Type*} [TopologicalSpace Y] {f : Y → X}
    (ha : Stable l A) (hf : Continuous f) : Stable l (fun i y => A i (f y)) := by
  intro y ε hε
  obtain ⟨V,hV,hv⟩ := ha (f y) ε hε
  exact ⟨f ⁻¹' V,(hf.tendsto _).eventually hV,hv.mono fun _ hi _ hy => hi _ hy⟩

theorem Stable.uniform (ha : Stable l A) (ht : Vanishes l A) :
    TendstoLocallyUniformly A (fun _ => 0) l := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  obtain ⟨V,hV,hv⟩ := ha x _ (half_pos hε)
  refine ⟨V,hV,?_⟩
  filter_upwards [hv,Metric.tendsto_nhds.mp (ht x) _ (half_pos hε)] with i hi h
  intro y hy
  rw [dist_zero_right] at h
  rw [dist_zero_left]
  exact (norm_le_norm_sub_add _ (A i x)).trans_lt ((add_lt_add_of_le_of_lt (hi y hy) h).trans_eq
    (add_halves _))

theorem Stable.uniformOn (ha : Stable l A) (ht : Vanishes l A) {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn A (fun _ => 0) l K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (ha.uniform ht).tendstoLocallyUniformlyOn

variable {J : Type*} [Fintype J] {F : ι → (J → ℂ) → ℂ} {B L : ℝ}
    {P : ι → (J → ℝ) → ℂ}

def echoes (F : ι → (J → ℂ) → ℂ) (i : ι) (t : J → ℝ) := F i (actual t)

def Approximated (l : Filter ι) (P : ι → (J → ℝ) → ℂ) : Prop :=
  ∀ δ > 0, ∃ B : ℝ, ∃ F : ι → (J → ℂ) → ℂ, Tube l F B ∧ Slice l F B ∧
    ∀ᶠ i in l, ∀ t, ‖F i (actual t) - P i t‖ ≤ δ

omit [Fintype J] in
theorem Stable.moves (h : Stable l P) (t : J → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, ∀ x : ℝ, |x| ≤ r → ‖P i (moved t x) - P i t‖ ≤ δ := by
  obtain ⟨V,hV,hv⟩ := h t δ hδ
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), moved t x ∈ V := by
    have hc : Continuous (moved t) := by unfold moved;fun_prop
    have hzero : moved t 0 = t := by ext j; simp [moved]
    exact (hc.tendsto 0).eventually (by rwa [hzero])
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨r/2,half_pos hr,hv.mono fun i hi x hx => hi _ (hs ?_)⟩
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
  exact hx.trans_lt (half_lt_self hr)

theorem Approximated.real (ha : Approximated l P) (hp : Stable l P) :
    Vanishes l P := by
  intro t
  apply BoundaryApproximation.tendsto
  intro δ hδ
  obtain ⟨B,F,hf,hs,hb⟩ := ha _ (half_pos hδ)
  obtain ⟨r,K,hr,hK,hh,ht⟩ := hf.vertical hs t
  obtain ⟨s,hs,hc⟩ := hp.moves t (half_pos hδ)
  refine ⟨fun i z => F i (along (actual t) 1 z),min r s,K,lt_min hr hs,hK,
    fun i => hf.entire i _ _,?_,?_,fun u hu => ht u ⟨hu.1,hu.2.trans_le (min_le_left _ _)⟩⟩
  · filter_upwards [hh] with i hi
    intro z hz
    rw [halfDisk_mem] at hz
    exact hi z (halfDisk_mem.mpr ⟨hz.1.trans (min_le_left _ _),hz.2⟩)
  filter_upwards [hb,hc] with i hi hj
  intro x hx
  rw [moved_actual,← sub_add_sub_cancel _ (P i (moved t x)) _]
  exact (norm_add_le _ _).trans ((add_le_add (hi _) (hj x (hx.trans (min_le_right _ _)))).trans_eq
    (add_halves _))

theorem Tube.real_of_slice (h : Tube l F B) (hs : Slice l F B) (hc : Stable l (echoes F)) :
    Vanishes l (echoes F) := by
  refine Approximated.real (fun δ hδ => ⟨B,F,h,hs,.of_forall fun i t => ?_⟩) hc
  simpa [echoes] using hδ.le

theorem Tube.window_iff_slice [l.NeBot] [l.IsCountablyGenerated] (h : Tube l F B)
    (hL : 0 < L) (hc : Stable l (echoes F)) : Window l F L ↔ Slice l F B :=
  ⟨h.slice_of_window hL,fun hs t _ => h.real_of_slice hs hc t⟩

theorem Tube.short_pulses [l.NeBot] [l.IsCountablyGenerated] (h : Tube l F B)
    (hL : 0 < L) (hc : Stable l (echoes F)) (hw : Window l F L) :
    TendstoLocallyUniformly (echoes F) (fun _ => 0) l :=
  hc.uniform (h.real_of_slice (h.slice_of_window hL hw) hc)

end Quench.Protocol
end
