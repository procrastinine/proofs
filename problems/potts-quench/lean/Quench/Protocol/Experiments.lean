module

public import Quench.Protocol.Detector

/-!
# Finite-strength protocols from short fixed-strength pulses

Other preparation and control parameters form a space of settings.
The real times are independent signed coordinates. The same schedule
in the two systems specifies the initial imaginary-time source and
the profiles with a fractional preparation. A detector can be measured
on any fixed path in a longer experiment with extra pulses.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι α J X Y : Type*} [Fintype α] [Fintype J] [TopologicalSpace X]
    {l : Filter ι} {W V : ι → Marks α} {U T : Majorant}
    {A B : ι → X × (J → ℝ) → ℂ} {P Q : PulseFamily ι α}
    {D E : ι → Y → ℂ} {L : ℝ}

structure Schedule (α J X : Type*) where
  initial : X → Profile α
  mixed : X → ℝ → (J → ℝ) → Profile α

structure Experiment (l : Filter ι) (W : ι → Marks α) (S : Schedule α J X)
    (A : ι → X × (J → ℝ) → ℂ) : Prop where
  stable : Stable l A
  preparation : ∀ x, ∃ p F, Prepared l W (S.initial x) p (S.mixed x) F (fun i t => A i (x,t))

variable {S : Schedule α J X}

theorem Experiment.fixed (ha : Experiment l W S A) (x : X) :
    Stable l (fun i t => A i (x,t)) :=
  ha.stable.comp (continuous_const.prodMk continuous_id)

variable [l.IsCountablyGenerated]

theorem Experiment.agreement (ha : Experiment l W S A) (hb : Experiment l V S B)
    (hw : Dominated W U) (hv : Dominated V T) (hd : Words l (fun i => W i - V i)) :
    Vanishes l (fun i y => A i y - B i y) := by
  rintro ⟨x,t⟩
  obtain ⟨p,F,h₁⟩ := ha.preparation x
  obtain ⟨q,G,h₂⟩ := hb.preparation x
  exact (h₁.approximate h₂ hw hv hd).real ((ha.fixed x).sub (hb.fixed x)) t

theorem Experiment.compare (ha : Experiment l W S A) (hb : Experiment l V S B)
    (hw : Dominated W U) (hv : Dominated V T) (hd : Words l (fun i => W i - V i)) :
    TendstoLocallyUniformly (fun i y => A i y - B i y) (fun _ => 0) l :=
  (ha.stable.sub hb.stable).uniform (ha.agreement hb hw hv hd)

theorem Experiment.limit [l.NeBot] (ha : Experiment l W S A)
    (hw : Dominated W U) (hd : WordLimits l W) (z : X × (J → ℝ)) :
    HasLimit l (fun i => A i z) := by
  obtain ⟨p,F,h⟩ := ha.preparation z.1
  obtain ⟨f,_,hf⟩ := h.limits hw hd (ha.fixed z.1)
  exact ⟨_,hf.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z.2)⟩

theorem Experiment.limits [l.NeBot] (ha : Experiment l W S A)
    (hw : Dominated W U) (hd : WordLimits l W) :
    ∃ f, Continuous f ∧ TendstoLocallyUniformly A f l :=
  ha.stable.limits (ha.limit hw hd)

section
variable [TopologicalSpace Y] {test : Y → ℝ → X × (J → ℝ)}

theorem Experiment.detectors (ha : Experiment l W S A) (hb : Experiment l V S B)
    (hw : Dominated W U) (hv : Dominated V T) (hd : Words l (fun i => W i - V i))
    (hD : Probe l (fun i y s => A i (test y s)) D)
    (hE : Probe l (fun i y s => B i (test y s)) E) :
    TendstoLocallyUniformly (fun i y => D i y - E i y) (fun _ => 0) l :=
  hD.compare hE fun s y => ha.agreement hb hw hv hd (test y s)

theorem Experiment.detector_limits [l.NeBot] (ha : Experiment l W S A)
    (hw : Dominated W U) (hd : WordLimits l W)
    (hD : Probe l (fun i y s => A i (test y s)) D) :
    ∃ f, Continuous f ∧ TendstoLocallyUniformly D f l :=
  hD.limits fun s y => ha.limit hw hd (test y s)

end

variable [l.NeBot]

theorem PulseWindow.experiment (h : PulseWindow l (P-Q) L)
    (hL : 0 < L) (hp : PulseRays l W P) (hq : PulseRays l V Q)
    (hw : Dominated W U) (hv : Dominated V T) (hs : StableWords l W) (ht : StableWords l V)
    (ha : Experiment l W S A) (hb : Experiment l V S B) :
    TendstoLocallyUniformly (fun i z => A i z - B i z) (fun _ => 0) l :=
  ha.compare hb hw hv ((hp.sub hq hw hv).words (hw.sub hv) (hs.sub ht) hL h)

theorem PulseWindow.detectors [TopologicalSpace Y] {test : Y → ℝ → X × (J → ℝ)}
    (h : PulseWindow l (P-Q) L) (hL : 0 < L)
    (hp : PulseRays l W P) (hq : PulseRays l V Q)
    (hw : Dominated W U) (hv : Dominated V T) (hs : StableWords l W) (ht : StableWords l V)
    (ha : Experiment l W S A) (hb : Experiment l V S B)
    (hD : Probe l (fun i y s => A i (test y s)) D)
    (hE : Probe l (fun i y s => B i (test y s)) E) :
    TendstoLocallyUniformly (fun i y => D i y - E i y) (fun _ => 0) l :=
  ha.detectors hb hw hv ((hp.sub hq hw hv).words (hw.sub hv) (hs.sub ht) hL h) hD hE

theorem PulseLimits.words (h : PulseLimits l P L) (hL : 0 < L)
    (hp : PulseRays l W P) (hw : Dominated W U) (hs : StableWords l W) : WordLimits l W :=
  wordLimits_iff.mpr ((hp.pairs hw).words hw.pairs hs.pairs hL (pulseLimits_iff.mp h))

theorem PulseLimits.experiment (h : PulseLimits l P L) (hL : 0 < L)
    (hp : PulseRays l W P) (hw : Dominated W U) (hs : StableWords l W)
    (ha : Experiment l W S A) :
    ∃ f, Continuous f ∧ TendstoLocallyUniformly A f l :=
  ha.limits hw (h.words hL hp hw hs)

theorem PulseLimits.detectors [TopologicalSpace Y] {test : Y → ℝ → X × (J → ℝ)}
    (h : PulseLimits l P L) (hL : 0 < L)
    (hp : PulseRays l W P) (hw : Dominated W U) (hs : StableWords l W)
    (ha : Experiment l W S A) (hD : Probe l (fun i y s => A i (test y s)) D) :
    ∃ f, Continuous f ∧ TendstoLocallyUniformly D f l :=
  ha.detector_limits hw (h.words hL hp hw hs) hD

end Quench.Protocol
end
