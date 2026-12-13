module

public import Quench.Protocol.Overlap

/-!
# A changed Gibbs preparation

An auxiliary trace frees a small positive fraction of the thermal
circle for complex durations. Agreement at those durations comes
from a normalized partition function. Taking the real boundary
at fixed fraction and then reducing it to zero avoids any uniform
positive lower bound on the available imaginary time.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι κ J α : Type*} {l : Filter ι} {d : Filter κ} {g : κ → ι}
    {F G : ℝ → ι → (J → ℂ) → ℂ} {A B : ι → (J → ℝ) → ℂ}
    {p q : ι → ℝ} {W V : ι → Marks α} {U T : Majorant}
    {h : Profile α} {c : ℝ → (J → ℝ) → Profile α}

def Replaceable (l : Filter ι) (F : ℝ → ι → (J → ℂ) → ℂ)
    (A : ι → (J → ℝ) → ℂ) :=
  ∃ D : ℝ, ∀ e ∈ Ioo (0:ℝ) (1/2), ∀ᶠ i in l, ∀ t, ‖F e i (actual t) - A i t‖^2 ≤ 2*e*D

theorem replaceable_of_overlap {D : ℝ}
    (ho : ∀ᶠ i in l, ∃ n m : ℕ, ∃ H : GibbsPair (Fin n) (Fin m), H.entropy ≤ D ∧
      ∀ t, ∃ v : Fin n × Fin m → ℂ, (∀ j, ∑ k, ‖v (j,k)‖^2 ≤ 1) ∧
        A i t = H.reading v 0 ∧ ∀ e ∈ Ioo (0:ℝ) (1/2), F e i (actual t) = H.reading v e) :
    Replaceable l F A := by
  refine ⟨D,fun e he => ?_⟩
  filter_upwards [ho] with i hi
  obtain ⟨n,m,H,hd,hv⟩ := hi
  intro t
  obtain ⟨v,hr,ha,hf⟩ := hv t
  rw [hf e he,ha]
  exact (H.change_sq hr he.1.le he.2.le).trans
    (mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) he.1.le))

theorem Replaceable.map (hr : Replaceable l F A) (hg : Tendsto g d l) :
    Replaceable d (fun e i => F e (g i)) (fun i => A (g i)) := by
  obtain ⟨D,h⟩ := hr
  exact ⟨D,fun e he => hg.eventually (h e he)⟩

theorem Replaceable.small (hr : Replaceable l F A) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ i in l, ∀ t, ‖F e i (actual t) - A i t‖ ≤ δ := by
  obtain ⟨D,h⟩ := hr
  have ht : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : ∀ᶠ e in 𝓝[>] (0:ℝ), 2*e*D < δ^2 :=
    ((ht.const_mul 2).mul_const D).eventually_lt_const (by simpa using sq_pos_of_pos hδ)
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const (half_pos one_pos),hh] with e he he' hs
  exact (h e ⟨he,he'⟩).mono fun _ hi t =>
    (sq_le_sq₀ (norm_nonneg _) hδ.le).mp ((hi t).trans hs.le)

variable [Fintype J] [Fintype α]

structure Prepared (l : Filter ι) (W : ι → Marks α) (h : Profile α)
    (p : ι → ℝ) (c : ℝ → (J → ℝ) → Profile α)
    (F : ℝ → ι → (J → ℂ) → ℂ) (A : ι → (J → ℝ) → ℂ) : Prop where
  pressure : Pressure l W h p
  tube : ∀ e ∈ Ioo (0:ℝ) (1/2), Tube l (F e) e
  expansion : ∀ e ∈ Ioo (0:ℝ) (1/2), ∀ u ∈ durations J e, (∃ R, BoundedField (c e u) R) ∧
    ∀ i, F e i (imaginary u) = normalized (1-e) (partition (W i) (c e u)) (p i)
  replace : Replaceable l F A

theorem Prepared.map (ha : Prepared l W h p c F A) (hg : Tendsto g d l) :
    Prepared d (fun i => W (g i)) h (fun i => p (g i)) c
      (fun e i => F e (g i)) (fun i => A (g i)) where
  pressure := ha.pressure.map hg
  tube e he := (ha.tube e he).map hg
  expansion e he u hu := ⟨(ha.expansion e he u hu).1,fun i => (ha.expansion e he u hu).2 (g i)⟩
  replace := ha.replace.map hg

variable [l.IsCountablyGenerated]

theorem Prepared.slice (ha : Prepared l W h p c F A) (hb : Prepared l V h q c G B)
    (hw : Dominated W U) (hv : Dominated V T) (hd : Words l (fun i => W i - V i))
    {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) :
    Slice l (fun i z => F e i z - G e i z) e := by
  intro u hu
  obtain ⟨⟨R,hR⟩,hf⟩ := ha.expansion e he u hu
  have hg := (hb.expansion e he u hu).2
  exact (ha.pressure.normalized hb.pressure hw hv hd hR (1-e)).congr
    fun i => congrArg₂ (· - ·) (hf i).symm (hg i).symm

theorem Prepared.approximate (ha : Prepared l W h p c F A) (hb : Prepared l V h q c G B)
    (hw : Dominated W U) (hv : Dominated V T) (hd : Words l (fun i => W i - V i)) :
    Approximated l (fun i t => A i t - B i t) := by
  intro δ hδ
  have ht : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo (0:ℝ) (1/2) :=
    Ioo_mem_nhdsGT (half_pos one_pos)
  obtain ⟨e,he,hf,hg⟩ := (ht.and ((ha.replace.small (half_pos hδ)).and
    (hb.replace.small (half_pos hδ)))).exists
  refine ⟨e,_,(ha.tube e he).sub (hb.tube e he),ha.slice hb hw hv hd he,?_⟩
  filter_upwards [hf,hg] with i hi hj
  intro t
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (hi t) (hj t)).trans_eq (add_halves _))

theorem Prepared.compare (ha : Prepared l W h p c F A) (hb : Prepared l V h q c G B)
    (hw : Dominated W U) (hv : Dominated V T) (hd : Words l (fun i => W i - V i))
    (hs : Stable l A) (ht : Stable l B) :
    TendstoLocallyUniformly (fun i t => A i t - B i t) (fun _ => 0) l :=
  (hs.sub ht).uniform ((ha.approximate hb hw hv hd).real (hs.sub ht))

theorem Prepared.limits [l.NeBot] (ha : Prepared l W h p c F A)
    (hw : Dominated W U) (hl : WordLimits l W) (hs : Stable l A) :
    ∃ f, Continuous f ∧ TendstoLocallyUniformly A f l := by
  apply hs.limits
  intro t
  rw [hasLimit_iff]
  exact ((ha.map tendsto_fst).approximate (ha.map tendsto_snd) (hw.map _) (hw.map _)
    (wordLimits_iff.mp hl)).real ((hs.map tendsto_fst).sub (hs.map tendsto_snd)) t

end Quench.Protocol
end
