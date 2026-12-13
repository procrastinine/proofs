module

public import Quench.Protocol.Gibbs

/-!
# Reading a detector with one extra signed pulse

At a fixed real pulse length the difference quotient is a linear
combination of two echoes. A local modulus for the derivative makes
its error uniform in system size. This step allows the modulus, and
therefore the pulse length, to depend on the desired accuracy.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι κ X : Type*} {l : Filter ι} {d : Filter κ} {g : κ → ι}

def quotient (f : ℝ → ℂ) (s : ℝ) : ℂ := (I / (s : ℂ)) * (f s - f 0)

theorem quotient_error {f : ℝ → ℂ} {s δ : ℝ} {a : ℂ} (hs : 0 < s)
    (hd : ∀ t ∈ Icc 0 s, ∃ u : ℂ, HasDerivAt f (-I*u) t ∧ ‖u-a‖ ≤ δ) :
    ‖quotient f s - a‖ ≤ δ := by
  let F := fun t : ℝ => f t - (t:ℂ)*(-I*a)
  have ht : ∀ t ∈ Icc 0 s, HasDerivWithinAt F (deriv F t) (Icc 0 s) t ∧ ‖deriv F t‖ ≤ δ := by
    intro t ht
    obtain ⟨u,hu,hb⟩ := hd t ht
    have hc : HasDerivAt (fun r : ℝ => (r:ℂ)*(-I*a)) (-I*a) t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const (-I*a)
    have he : HasDerivAt F (-I*u - -I*a) t := hu.sub hc
    rw [he.deriv,← mul_sub]
    exact ⟨by rw [mul_sub]; exact he.hasDerivWithinAt,by simpa [norm_mul] using hb⟩
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (fun t h => (ht t h).1)
    (fun t h => (ht t ⟨h.1,h.2.le⟩).2) s (right_mem_Icc.mpr hs.le)
  rw [sub_zero] at hh
  have he : quotient f s - a = I / (s:ℂ) * (F s - F 0) := by
    unfold quotient F
    have hn := ofReal_ne_zero.mpr hs.ne'
    field_simp
    ring_nf
    simp [I_sq]
    ring
  rw [he,norm_mul,norm_div,norm_I,Complex.norm_of_nonneg hs.le]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1/s)).trans_eq (by field)

variable [TopologicalSpace X] {A B : ι → X → ℂ} {E F : ι → X → ℝ → ℂ}

theorem Stable.const_mul (h : Stable l A) (z : ℂ) :
    Stable l (fun i x => z * A i x) := by
  intro x ε hε
  obtain ⟨V,hV,hv⟩ := h x (ε/(‖z‖+1)) (by positivity)
  refine ⟨V,hV,hv.mono fun i hi y hy => ?_⟩
  rw [← mul_sub,norm_mul]
  have ht := (le_div_iff₀ (by positivity : 0 < ‖z‖+1)).mp (hi y hy)
  nlinarith [norm_nonneg (A i y - A i x)]

structure Probe (l : Filter ι) (E : ι → X → ℝ → ℂ) (A : ι → X → ℂ) : Prop where
  stable : ∀ s, Stable l (fun i x => E i x s)
  derivative : ∀ x, ∀ δ > 0, ∃ V ∈ 𝓝 x, ∃ r > (0:ℝ), ∀ᶠ i in l, ∀ y ∈ V, ∀ t ∈ Icc 0 r,
    ∃ u : ℂ, HasDerivAt (E i y) (-I*u) t ∧ ‖u-A i y‖ ≤ δ

theorem Probe.map (h : Probe l E A) (hg : Tendsto g d l) :
    Probe d (fun i => E (g i)) (fun i => A (g i)) where
  stable s := (h.stable s).map hg
  derivative x δ hδ := by
    obtain ⟨V,hV,r,hr,hv⟩ := h.derivative x δ hδ
    exact ⟨V,hV,r,hr,hg.eventually hv⟩

theorem Probe.sub (h : Probe l E A) (k : Probe l F B) :
    Probe l (fun i x s => E i x s - F i x s) (fun i x => A i x - B i x) where
  stable s := (h.stable s).sub (k.stable s)
  derivative x δ hδ := by
    obtain ⟨V,hV,r,hr,hv⟩ := h.derivative x _ (half_pos hδ)
    obtain ⟨U,hU,s,hs,hu⟩ := k.derivative x _ (half_pos hδ)
    refine ⟨V ∩ U,inter_mem hV hU,min r s,lt_min hr hs,?_⟩
    filter_upwards [hv,hu] with i hi hj
    intro y hy t ht
    obtain ⟨a,ha,hb⟩ := hi y hy.1 t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
    obtain ⟨b,hc,hd⟩ := hj y hy.2 t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
    refine ⟨a-b,by rw [mul_sub]; exact ha.sub hc,?_⟩
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add hb hd).trans_eq (add_halves _))

theorem Probe.read (h : Probe l E A) (x : X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V ∈ 𝓝 x, ∃ s > (0:ℝ), ∀ᶠ i in l, ∀ y ∈ V, ‖quotient (E i y) s - A i y‖ ≤ δ := by
  obtain ⟨V,hV,s,hs,hv⟩ := h.derivative x δ hδ
  exact ⟨V,hV,s,hs,hv.mono fun _ hi y hy => quotient_error hs (hi y hy)⟩

theorem Probe.detector_stable (h : Probe l E A) : Stable l A := by
  intro x ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨V,hV,s,_,hv⟩ := h.read x hp
  have hs : Stable l (fun i y => quotient (E i y) s) :=
    ((h.stable s).sub (h.stable 0)).const_mul _
  obtain ⟨U,hU,hu⟩ := hs x _ hp
  refine ⟨V ∩ U,inter_mem hV hU,?_⟩
  filter_upwards [hv,hu] with i hi hj
  intro y hy
  have h1 := hi x (mem_of_mem_nhds hV)
  have h2 := hi y hy.1
  have h3 := hj y hy.2
  rw [norm_sub_rev] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (quotient (E i y) s) _).trans (by
    linarith [norm_sub_le_norm_sub_add_norm_sub (quotient (E i y) s) (quotient (E i x) s) (A i x)])

theorem Probe.detect (h : Probe l E A) (he : ∀ s, Vanishes l (fun i x => E i x s)) :
    Vanishes l A := by
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨V,hV,s,_,hv⟩ := h.read x (half_pos hε)
  have ht : Tendsto (fun i => quotient (E i x) s) l (𝓝 0) := by
    simpa [quotient] using ((he s x).sub (he 0 x)).const_mul (I / (s : ℂ))
  filter_upwards [hv,Metric.tendsto_nhds.mp ht _ (half_pos hε)] with i hi hj
  rw [dist_zero_right] at hj ⊢
  have hh := hi x (mem_of_mem_nhds hV)
  rw [norm_sub_rev] at hh
  exact (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add_of_le_of_lt hh hj).trans_eq
    (add_halves _))

theorem Probe.compare (h : Probe l E A) (k : Probe l F B)
    (he : ∀ s x, Tendsto (fun i => E i x s - F i x s) l (𝓝 0)) :
    TendstoLocallyUniformly (fun i x => A i x - B i x) (fun _ => 0) l :=
  (h.sub k).detector_stable.uniform ((h.sub k).detect he)

theorem Probe.limits [l.NeBot] (h : Probe l E A)
    (he : ∀ s x, HasLimit l (fun i => E i x s)) :
    ∃ f, Continuous f ∧ TendstoLocallyUniformly A f l := by
  apply h.detector_stable.limits
  intro x
  rw [hasLimit_iff]
  exact ((h.map tendsto_fst).sub (h.map tendsto_snd)).detect
    (fun s y => hasLimit_iff.mp (he s y)) x

end Quench.Protocol
end
