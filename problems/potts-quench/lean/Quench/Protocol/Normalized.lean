module

public import Quench.Protocol.Limits

/-!
# Normalized equilibrium readings

The initial Gibbs weight introduces a power of a partition function
ratio. The ratio need only stay bounded below by a positive constant.
The ordered expansions give the upper bounds and control changes
in numerator and denominator, even if neither has an individual limit.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open Metric

variable {ι α : Type*} {l : Filter ι}
    {X Y : ι → ℂ} {p q : ι → ℝ} {s a b M : ℝ}

def normalized (s : ℝ) (x : ℂ) (p : ℝ) : ℂ := x / ((p ^ s : ℝ) : ℂ)

theorem normalized_continuous (ha : 0 < a) (s : ℝ) :
    ContinuousOn (fun z : ℂ × ℝ => normalized s z.1 z.2) (closedBall (0:ℂ) M ×ˢ Icc a b) := by
  intro z hz
  have h := ha.trans_le hz.2.1
  exact (continuousAt_fst.div (continuous_ofReal.continuousAt.comp
    (continuousAt_snd.rpow_const (Or.inl h.ne'))) (ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos h s).ne')).continuousWithinAt

theorem normalized_compare (ha : 0 < a) (s : ℝ)
    (hb : ∀ᶠ i in l, (X i,p i) ∈ closedBall (0:ℂ) M ×ˢ Icc a b ∧
      (Y i,q i) ∈ closedBall (0:ℂ) M ×ˢ Icc a b)
    (ht : Tendsto (fun i => X i - Y i) l (𝓝 0))
    (hu : Tendsto (fun i => p i - q i) l (𝓝 0)) :
    Tendsto (fun i => normalized s (X i) (p i) - normalized s (Y i) (q i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc := ((isCompact_closedBall (0:ℂ) M).prod (isCompact_Icc (a := a) (b := b))).uniformContinuousOn_of_continuous (normalized_continuous ha s)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  filter_upwards [hb,Metric.tendsto_nhds.mp ht δ hδ,Metric.tendsto_nhds.mp hu δ hδ] with i hi hj hk
  rw [dist_zero_right,← dist_eq_norm] at hj hk ⊢
  exact hd _ hi.1 _ hi.2 (by rw [Prod.dist_eq]; exact max_lt hj hk)

variable [Fintype α] {W V : ι → Marks α} {U T : Majorant} {c h : Profile α} {R : ℝ}

theorem Dominated.partition_bound (hw : Dominated W U) (hc : BoundedField c R) :
    ∃ K : ℝ, ∀ i, ‖partition (W i) c‖ ≤ K :=
  ⟨_,fun i => hw.pairing_bound hc.controlled i⟩

structure Pressure (l : Filter ι) (W : ι → Marks α) (h : Profile α) (p : ι → ℝ) : Prop where
  field : ∃ R, BoundedField h R
  value : ∀ i, (p i : ℂ) = partition (W i) h
  lower : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in l, a ≤ p i

theorem Pressure.bounds (hp : Pressure l W h p) (hw : Dominated W U) :
    ∃ a b : ℝ, 0 < a ∧ ∀ᶠ i in l, p i ∈ Icc a b := by
  obtain ⟨a,ha,hl⟩ := hp.lower
  obtain ⟨R,hr⟩ := hp.field
  obtain ⟨b,hb⟩ := hw.partition_bound hr
  refine ⟨a,b,ha,hl.mono fun i hi => ⟨hi,?_⟩⟩
  have ht := hb i
  rw [← hp.value i,norm_real,Real.norm_of_nonneg (ha.le.trans hi)] at ht
  exact ht

theorem Pressure.map {κ : Type*} {d : Filter κ} {g : κ → ι} (hp : Pressure l W h p)
    (hg : Tendsto g d l) :
    Pressure d (fun i => W (g i)) h (fun i => p (g i)) where
  field := hp.field
  value i := hp.value (g i)
  lower := by
    obtain ⟨a,ha,hl⟩ := hp.lower
    exact ⟨a,ha,hg.eventually hl⟩

variable [l.IsCountablyGenerated]

theorem Words.difference (hd : Words l (fun i => W i - V i))
    (hw : Dominated W U) (hv : Dominated V T) (hc : BoundedField c R) :
    Tendsto (fun i => Quench.Protocol.partition (W i) c - Quench.Protocol.partition (V i) c) l (𝓝 0) :=
  (hd.partition (hw.sub hv) hc).congr (hw.partition_sub hv hc)

theorem Pressure.compare (hp : Pressure l W h p) (hq : Pressure l V h q)
    (hw : Dominated W U) (hv : Dominated V T)
    (hd : Words l (fun i => W i - V i)) :
    Tendsto (fun i => p i - q i) l (𝓝 0) := by
  obtain ⟨R,hr⟩ := hp.field
  have ht := hd.difference hw hv hr
  simp only [← hp.value,← hq.value,← ofReal_sub] at ht
  simpa [Function.comp_def] using (continuous_re.tendsto _).comp ht

theorem Pressure.normalized (hp : Pressure l W h p) (hq : Pressure l V h q)
    (hw : Dominated W U) (hv : Dominated V T) (hd : Words l (fun i => W i - V i))
    (hc : BoundedField c R) (s : ℝ) :
    Tendsto (fun i => normalized s (partition (W i) c) (p i) -
      normalized s (partition (V i) c) (q i)) l (𝓝 0) := by
  obtain ⟨a,b,ha,hp'⟩ := hp.bounds hw
  obtain ⟨u,v,hu,hq'⟩ := hq.bounds hv
  obtain ⟨K,hK⟩ := hw.partition_bound hc
  obtain ⟨M,hM⟩ := hv.partition_bound hc
  refine normalized_compare (b := max b v) (M := max K M) (lt_min ha hu) s ?_
    (hd.difference hw hv hc) (hp.compare hq hw hv hd)
  filter_upwards [hp',hq'] with i hi hj
  exact ⟨⟨mem_closedBall.mpr (by simpa using (hK i).trans (le_max_left K M)),
      (min_le_left a u).trans hi.1,hi.2.trans (le_max_left b v)⟩,
    ⟨mem_closedBall.mpr (by simpa using (hM i).trans (le_max_right K M)),
      (min_le_right a u).trans hj.1,hj.2.trans (le_max_right b v)⟩⟩

end Quench.Protocol
end
