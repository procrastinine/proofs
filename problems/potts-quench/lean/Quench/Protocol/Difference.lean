module

public import Quench.Protocol.Rays

/-!
# Comparing distinct systems

Differences of hierarchies retain a common majorant. Both the
duration estimates and the ordered expansion commute with changes
of index and subtraction. In particular the two systems being
compared may vary independently.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory

variable {α ι κ X : Type*} {l : Filter ι} {d : Filter κ} {g : κ → ι}
    {W V : ι → Marks α} {U T : Majorant} {c : Profile α} {R : ℝ}

theorem Dominated.map (h : Dominated W U) (g : κ → ι) :
    Dominated (fun i => W (g i)) U where
  support i := h.support (g i)
  meas i := h.meas (g i)
  bound i := h.bound (g i)
  nonneg := h.nonneg
  integrable := h.integrable
  tail := h.tail

theorem Dominated.sub (h : Dominated W U) (k : Dominated V T) :
    Dominated (fun i => W i - V i) (U+T) where
  support i n a x hx := by simp [h.support i n a x hx,k.support i n a x hx]
  meas i n a := (h.meas i n a).sub (k.meas i n a)
  bound i n a x := (norm_sub_le _ _).trans (add_le_add (h.bound i n a x) (k.bound i n a x))
  nonneg n x := add_nonneg (h.nonneg n x) (k.nonneg n x)
  integrable n := (h.integrable n).add (k.integrable n)
  tail R hr := by
    simp only [Pi.add_apply,integral_add (h.integrable _) (k.integrable _),add_mul]
    exact (h.tail R hr).add (k.tail R hr)

theorem Dominated.partition_sub [Fintype α] (h : Dominated W U) (k : Dominated V T)
    (hc : BoundedField c R) (i : ι) :
    partition (W i - V i) c = partition (W i) c - partition (V i) c := by
  rw [partition,partition,partition,pairing,pairing,pairing,← (h.summable hc.controlled i).tsum_sub
    (k.summable hc.controlled i)]
  apply tsum_congr
  intro n
  simp only [orderTerm,Pi.sub_apply,sub_mul,integral_sub (h.mul_int hc.controlled _ _ _)
    (k.mul_int hc.controlled _ _ _),Finset.sum_sub_distrib]

theorem Stable.map [TopologicalSpace X] {A : ι → X → ℂ} (h : Stable l A)
    (hg : Tendsto g d l) : Stable d (fun i x => A (g i) x) := by
  intro x ε hε
  obtain ⟨s,hs,ht⟩ := h x ε hε
  exact ⟨s,hs,hg.eventually ht⟩

theorem StableWords.map (h : StableWords l W) (hg : Tendsto g d l) :
    StableWords d (fun i => W (g i)) := by
  intro m a x hx ε hε
  obtain ⟨s,hs,ht⟩ := h m a x hx ε hε
  exact ⟨s,hs,hg.eventually ht⟩

theorem StableWords.sub (h : StableWords l W) (k : StableWords l V) :
    StableWords l (fun i => W i - V i) := by
  intro m a x hx ε hε
  obtain ⟨s,hs,hu⟩ := h m a x hx _ (half_pos hε)
  obtain ⟨t,ht,hv⟩ := k m a x hx _ (half_pos hε)
  refine ⟨s ∩ t,inter_mem hs ht,?_⟩
  filter_upwards [hu,hv] with i hi hj
  intro y hy
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (hi y hy.1) (hj y hy.2)).trans_eq (add_halves _))

section
variable {J : Type*} [Fintype J] {F G : ι → (J → ℂ) → ℂ} {B D : ℝ}

theorem Tube.map (h : Tube l F B) (hg : Tendsto g d l) :
    Tube d (fun i => F (g i)) B where
  positive := h.positive
  entire i := h.entire (g i)
  bound := by
    obtain ⟨K,hK,hb⟩ := h.bound
    exact ⟨K,hK,hg.eventually hb⟩

theorem Tube.shrink (h : Tube l F B) (hd : 0 < D) (hle : D ≤ B) : Tube l F D where
  positive := hd
  entire := h.entire
  bound := by
    obtain ⟨K,hK,hb⟩ := h.bound
    exact ⟨K,hK,hb.mono fun _ hi z hz => hi z ⟨hz.1,hz.2.trans hle⟩⟩

theorem Tube.sub (h : Tube l F B) (k : Tube l G B) :
    Tube l (fun i z => F i z - G i z) B where
  positive := h.positive
  entire i a b := (h.entire i a b).sub (k.entire i a b)
  bound := by
    obtain ⟨K,hK,hb⟩ := h.bound
    obtain ⟨M,hM,hc⟩ := k.bound
    refine ⟨K+M,add_pos hK hM,?_⟩
    filter_upwards [hb,hc] with i hi hj
    intro z hz
    exact (norm_sub_le _ _).trans (add_le_add (hi z hz) (hj z hz))

end

variable [Fintype α] {P Q : PulseFamily ι α}

def relabel (P : PulseFamily ι α) (g : κ → ι) : PulseFamily κ α :=
  fun m a A i => P m a A (g i)

theorem PulseRays.map (h : PulseRays l W P) (hg : Tendsto g d l) :
    PulseRays d (fun i => W (g i)) (relabel P g) := by
  intro m a A
  obtain ⟨B,hB,ht,he⟩ := (h m a A).analytic
  exact ⟨B,hB,ht.map hg,fun s hs i => he s hs (g i)⟩

theorem PulseRays.sub (h : PulseRays l W P) (k : PulseRays l V Q)
    (hw : Dominated W U) (hv : Dominated V T) :
    PulseRays l (fun i => W i - V i) (P-Q) := by
  intro m a A
  obtain ⟨B,hB,ht,he⟩ := (h m a A).analytic
  obtain ⟨D,hD,hu,hf⟩ := (k m a A).analytic
  have hm := lt_min hB hD
  have hp := one_pos.trans hm
  refine ⟨min B D,hm,(ht.shrink hp (min_le_left _ _)).sub
    (hu.shrink hp (min_le_right _ _)),fun s hs i => ?_⟩
  simp only [Pi.sub_apply,he s ⟨hs.1,hs.2.trans_le (min_le_left _ _)⟩ i,
    hf s ⟨hs.1,hs.2.trans_le (min_le_right _ _)⟩ i,
    hw.partition_sub hv ((pulses_field _ _).dilate s) i]

end Quench.Protocol
end
