module

public import Quench.Protocol.Boundary

/-!
# One complex parameter for a pulse train

A vertical interval inside a horizontal strip is a uniqueness set.
Convergence on a horizontal boundary interval also propagates into
the strip by first crossing a small semicircle.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open Metric

def strip (a b : ℝ) := {z : ℂ | z.im ∈ Ioo a b}
def slab (a b : ℝ) := {z : ℂ | z.im ∈ Icc a b}

variable {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {U : Set ℂ}
  {a b r s K d : ℝ} {w : ℂ}

theorem strip_open (a b : ℝ) : IsOpen (strip a b) := isOpen_Ioo.preimage continuous_im

theorem strip_convex (a b : ℝ) : Convex ℝ (strip a b) :=
  (convex_halfSpace_gt imLm.isLinear a).inter (convex_halfSpace_lt imLm.isLinear b)

theorem slab_convex (a b : ℝ) : Convex ℝ (slab a b) :=
  (convex_halfSpace_ge imLm.isLinear a).inter (convex_halfSpace_le imLm.isLinear b)

theorem strip_subset (a b : ℝ) : strip a b ⊆ slab a b :=
  fun _ hz => Ioo_subset_Icc_self hz

theorem halfDisk_subset (h : r ≤ d) : halfDisk r ⊆ slab (-d) 0 := by
  intro z hz
  have hh := halfDisk_mem.mp hz
  exact ⟨(abs_le.mp ((abs_im_le_norm z).trans (hh.1.trans h))).1,hh.2⟩

theorem path_frequent {P : ℂ → Prop} {v : ℝ → ℂ}
    (hc : ContinuousAt v s) (hi : Function.Injective v)
    (h : ∀ᶠ t in 𝓝 s, P (v t)) : ∃ᶠ z in 𝓝[≠] v s, P z := by
  have ht : Tendsto v (𝓝[≠] s) (𝓝[≠] v s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hi.ne ht
  exact ht.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

theorem down_frequent {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 s, P (down t)) :
    ∃ᶠ z in 𝓝[≠] down s, P z := by
  refine path_frequent (by unfold down;fun_prop) (fun x y hxy => ?_) h
  have hh := congrArg Complex.im hxy
  rwa [down_im,down_im,neg_inj] at hh

theorem vertical_criterion (hd : ∀ i, Differentiable ℂ (F i)) (hr : 0 < r) (hK : 0 < K)
    (hb : ∀ᶠ i in l, ∀ z ∈ strip (-r) r, ‖F i z‖ ≤ K)
    (ht : ∀ s : ℝ, |s| < r → Tendsto (fun i => F i (down s)) l (𝓝 0)) (x : ℝ) :
    Tendsto (fun i => F i x) l (𝓝 0) := by
  have hh := LocalBound.of_bounded (strip_open _ _) hK hb
  refine hh.continue_zero hd (strip_open _ _) (strip_convex _ _).isPreconnected
    (z := down 0) ?_ (down_frequent ?_) ?_
  · exact show (down 0).im ∈ Ioo (-r) r by simp [down_im,hr]
  · filter_upwards [(continuous_abs.tendsto 0).eventually
      (gt_mem_nhds (by simpa using hr : |(0:ℝ)| < r))] with s hs using ht _ hs
  exact show (x:ℂ).im ∈ Ioo (-r) r by simp [hr]

theorem slab_linear (hK : 0 ≤ K)
    (hb : ∀ᶠ i in l, ∀ z ∈ slab (-d) 0, ‖F i z‖ ≤ K * ‖z‖) :
    LocalBound l F (strip (-d) 0) := by
  intro z hz
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp ((strip_open _ _).mem_nhds hz)
  refine ⟨a/2,half_pos ha,K*(a+‖z‖)+1,by positivity,?_⟩
  filter_upwards [hb] with i hi
  intro v hv
  rw [show 2*(a/2)=a by ring] at hv
  have hv' : ‖v‖ ≤ a+‖z‖ := by
    rw [← dist_zero_right (a := v),← dist_zero_right (a := z)]
    exact (dist_triangle _ z _).trans (add_le_add (mem_ball.mp hv).le le_rfl)
  exact (hi v (strip_subset _ _ (hs hv))).trans ((mul_le_mul_of_nonneg_left hv' hK).trans
    (lt_add_one _).le)

theorem inward_strip (hd : ∀ i, Differentiable ℂ (F i)) (hr : 0 < r)
    (hrd : r ≤ d) (hK : 0 ≤ K)
    (hb : ∀ᶠ i in l, ∀ z ∈ slab (-d) 0, ‖F i z‖ ≤ K * ‖z‖)
    (ht : ∀ δ > 0, ∀ᶠ i in l, ∀ x : ℝ, |x| ≤ r → ‖F i x‖ ≤ δ)
    (hw : w ∈ strip (-d) 0) : Tendsto (fun i => F i w) l (𝓝 0) := by
  have hh := slab_linear hK hb
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  refine hh.continue_zero hd (strip_open _ _) (strip_convex _ _).isPreconnected
    (z := down s) ?_ (down_frequent ?_) hw
  · change (down s).im ∈ Ioo (-d) 0
    rw [down_im]
    exact ⟨neg_lt_neg (hs'.trans_le hrd),neg_lt_zero.mpr hs⟩
  filter_upwards [Ioo_mem_nhds hs hs'] with t ht'
  refine barrier_inward hd (mul_nonneg hK hr.le) ?_ ht ht'
  filter_upwards [hb] with i hi
  exact fun z hz => (hi _ (halfDisk_subset hrd hz)).trans
    (mul_le_mul_of_nonneg_left (halfDisk_mem.mp hz).1 hK)

end Quench.Protocol
end
