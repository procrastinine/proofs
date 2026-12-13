module

public import Quench.Protocol.Recovery

/-!
# The short, fixed-strength interference criterion

For each labelled arc pattern one real parameter dilates every
pulse and free gap together. The same ray at imaginary time is a
partition function with the dilated field. In the reverse direction
only one arc pattern at a time is used, so the observation interval
can depend on the pattern and the desired word order.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι α : Type*} {l : Filter ι} {W : ι → Marks α} {U : Majorant}
    {F : ι → ℂ → ℂ} {B L : ℝ}

def dilate (c : Profile α) (t : ℝ) : Profile α := fun x a => c (x/t) a

theorem dilate_one (c : Profile α) : dilate c 1 = c := by ext; simp [dilate]

theorem BoundedField.dilate {c : Profile α} {R : ℝ} (h : BoundedField c R) (t : ℝ) :
    BoundedField (dilate c t) R where
  nonneg := h.nonneg
  meas a := (h.meas a).comp (measurable_id.div_const t)
  bound x a := h.bound (x/t) a

def ray (F : ι → ℂ → ℂ) (i : ι) (z : Unit → ℂ) := F i (z ())

def realRay (F : ι → ℂ → ℂ) (i : ι) (t : ℝ) := F i t

def Short (l : Filter ι) (F : ι → ℂ → ℂ) (L : ℝ) :=
  ∀ t ∈ Ioo (0:ℝ) L, Tendsto (fun i => F i t) l (𝓝 0)

theorem ray_tube (hb : 0 < B) (hd : ∀ i, Differentiable ℂ (F i))
    (hf : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, ∀ z ∈ slab (-B) 0, ‖F i z‖ ≤ K) :
    Tube l (ray F) B where
  positive := hb
  entire i a b := (hd i).comp (show Differentiable ℂ (fun z => a () + z*b ()) by fun_prop)
  bound := by
    obtain ⟨K,hK,h⟩ := hf
    refine ⟨K,hK,h.mono fun i hi z hz => hi _ ⟨?_,?_⟩⟩
    · simpa [Fintype.sum_unique,depth,neg_le] using hz.2
    simpa [depth] using hz.1 ()

theorem Short.window (h : Short l F L) : Window l (ray F) L := by
  intro t ht
  exact h (t ()) ⟨ht.1 (),by simpa [Fintype.sum_unique] using ht.2⟩

variable [Fintype α]

structure ImaginaryRay (l : Filter ι) (W : ι → Marks α) (F : ι → ℂ → ℂ)
    (c : Profile α) : Prop where
  analytic : ∃ B : ℝ, 1 < B ∧ Tube l (ray F) B ∧
    ∀ s ∈ Ioo (0:ℝ) B, ∀ i, F i (down s) = partition (W i) (dilate c s)

variable {c : Profile α} {R : ℝ} {m : ℕ} {a : Fin m → α}

theorem ImaginaryRay.read [l.NeBot] [l.IsCountablyGenerated]
    (h : ImaginaryRay l W F c) (hL : 0 < L) (hs : Short l F L) :
    Tendsto (fun i => partition (W i) c) l (𝓝 0) := by
  obtain ⟨B,hB,ht,he⟩ := h.analytic
  have hu : (fun _ : Unit => (1:ℝ)) ∈ durations Unit B := ⟨fun _ => one_pos,by simpa⟩
  exact (ht.slice_of_window hL hs.window _ hu).congr fun i =>
    (he 1 ⟨one_pos,hB⟩ i).trans (by rw [dilate_one])

theorem ImaginaryRay.echo [l.IsCountablyGenerated] (h : ImaginaryRay l W F c)
    (hd : Dominated W U) (hw : Words l W) (hc : BoundedField c R)
    (hs : Stable l (realRay F)) :
    TendstoLocallyUniformly (realRay F) (fun _ => 0) l := by
  obtain ⟨B,_,ht,he⟩ := h.analytic
  have hi : Slice l (ray F) B := by
    intro u hu
    have h' : u () ∈ Ioo (0:ℝ) B :=
      ⟨hu.1 (),by simpa [Fintype.sum_unique] using hu.2⟩
    exact (hw.partition hd (hc.dilate (u ()))).congr fun i => (he _ h' i).symm
  have hr : Stable l (echoes (ray F)) := hs.comp (continuous_apply ())
  exact hs.uniform fun t => ht.real_of_slice hi hr (fun _ => t)

abbrev PulseFamily (ι α : Type*) := ∀ m, (Fin m → α) → Arcs m → ι → ℂ → ℂ

variable {P : PulseFamily ι α}

def PulseRays (l : Filter ι) (W : ι → Marks α) (P : PulseFamily ι α) :=
  ∀ m a A, ImaginaryRay l W (P m a A) (pulses A a)

def PulseWindow (l : Filter ι) (P : PulseFamily ι α) (L : ℝ) :=
  ∀ m a A, Short l (P m a A) L

theorem PulseRays.word [l.NeBot] [l.IsCountablyGenerated]
    (hp : PulseRays l W P) (hd : Dominated W U) (hs : StableWord l W m a)
    (h : ∀ A : Arcs m, ∃ L, 0 < L ∧ Short l (P m a A) L)
    {x : Angles m} (hx : Ordered x) :
    Tendsto (fun i => W i m a x) l (𝓝 0) := by
  have ht : PulseTests l W m a := by
    intro A
    obtain ⟨L,hL,hw⟩ := h A
    exact (hp m a A).read hL hw
  exact ht.word hd hs hx

theorem PulseRays.words [l.NeBot] [l.IsCountablyGenerated]
    (hp : PulseRays l W P) (hd : Dominated W U) (hs : StableWords l W)
    (hL : 0 < L) (h : PulseWindow l P L) : Words l W :=
  fun _ _ _ hx => hp.word hd (hs _ _) (fun A => ⟨L,hL,h _ _ A⟩) hx

theorem PulseRays.criterion [l.NeBot] [l.IsCountablyGenerated]
    (hp : PulseRays l W P) (hd : Dominated W U) (hs : StableWords l W)
    (hr : ∀ m a A, Stable l (realRay (P m a A))) (hL : 0 < L) :
    PulseWindow l P L ↔ Words l W := by
  refine ⟨hp.words hd hs hL,fun hw m a A t _ => ?_⟩
  exact ((hp m a A).echo hd hw (pulses_field _ _) (hr _ _ _)).tendstoLocallyUniformlyOn.tendsto_at
    (mem_univ t)

end Quench.Protocol
end
