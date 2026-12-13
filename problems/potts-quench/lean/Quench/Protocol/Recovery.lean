module

public import Quench.Protocol.Isolation

/-!
# Recovering separated words

Uniform local continuity at a single configuration allows recovery
of its point reading from the integrals over nearby boxes. A fixed
nonzero scale for each label can be absorbed in the definition of
its field. No small-strength limit is needed.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory Metric
open scoped ENNReal

variable {α ι : Type*} {m : ℕ} {x : Angles m} {l : Filter ι}
    {W : ι → Marks α} {U : Majorant} {a : Fin m → α}

theorem Ordered.small_box (ho : Ordered x) {V : Set (Angles m)} (hV : V ∈ 𝓝 x) :
    ∃ A : Arcs m, A.box ⊆ V ∧ 0 < volume.real A.box ∧ volume A.box < ∞ := by
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp hV
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j, 0 < x j-r ∧ x j+r < 1 := by
    refine eventually_all.mpr fun j => ?_
    exact ((ht.const_sub (x j)).eventually_const_lt (by simpa using (ho.2 j).1)).and
      ((ht.const_add (x j)).eventually_lt_const (by simpa using (ho.2 j).2))
  have hg : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j k, j < k → x j+r < x k-r := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases h : j < k
    · exact ((ht.const_add (x j)).eventually_lt (ht.const_sub (x k))
        (by simpa using ho.1 h)).mono fun _ hh _ => hh
    exact .of_forall fun _ hk => (h hk).elim
  obtain ⟨r,hr,hg,hu,hd⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (hg.and (hu.and (ht.eventually_lt_const hδ)))).exists
  let A : Arcs m := {
    band := fun j => Ioo (x j-r) (x j+r)
    interval := fun _ => ordConnected_Ioo
    inside := fun j _ hy => ⟨(hu j).1.trans hy.1,hy.2.trans (hu j).2⟩
    margin := fun j => ⟨x j+r,(hu j).2,fun _ hy => hy.2.le⟩
    before := fun j k h _ _ hy hz => hy.2.trans ((hg j k h).trans hz.1) }
  have he : A.box = ball x r := by
    ext y
    rw [mem_ball,dist_pi_lt_iff hr]
    apply forall_congr'
    intro j
    change x j-r < y j ∧ y j < x j+r ↔ dist (y j) (x j) < r
    rw [Real.dist_eq,abs_lt]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  refine ⟨A,?_⟩
  rw [he]
  have hf : volume (ball x r) < ∞ := isBounded_ball.measure_lt_top
  exact ⟨(ball_subset_ball hd.le).trans hB,
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' hf.ne,hf⟩

def StableWord (l : Filter ι) (W : ι → Marks α) (m : ℕ) (a : Fin m → α) :=
  ∀ x : Angles m, Ordered x → ∀ ε > 0, ∃ V ∈ 𝓝 x,
    ∀ᶠ i in l, ∀ y ∈ V, ‖W i m a y - W i m a x‖ ≤ ε

def StableWords (l : Filter ι) (W : ι → Marks α) := ∀ m a, StableWord l W m a

variable [Fintype α]

theorem PulseTests.word (hp : PulseTests l W m a) (h : Dominated W U)
    (hs : StableWord l W m a) (ho : Ordered x) :
    Tendsto (fun i => W i m a x) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨V,hV,hv⟩ := hs x ho _ (half_pos hε)
  obtain ⟨A,ha,hm,hf⟩ := ho.small_box hV
  filter_upwards [hv,Metric.tendsto_nhds.mp (hp.integral h A) _
    (mul_pos (half_pos hε) hm)] with i hi ht
  rw [dist_zero_right] at ht ⊢
  have hb := norm_setIntegral_le_of_norm_le_const
    (f := fun y => W i m a y - W i m a x) hf (fun y hy => hi y (ha hy))
  rw [integral_sub (h.int i m a).integrableOn (integrableOn_const hf.ne),
    setIntegral_const,norm_sub_rev] at hb
  have hh := (norm_le_norm_sub_add _ _).trans_lt (add_lt_add_of_le_of_lt hb ht)
  rw [norm_smul,Real.norm_of_nonneg hm.le] at hh
  exact (mul_lt_mul_iff_right₀ hm).mp (hh.trans_eq (by ring))

theorem pulseTests_iff_words [l.IsCountablyGenerated] (h : Dominated W U)
    (hs : StableWords l W) :
    (∀ m a, PulseTests l W m a) ↔ Words l W :=
  ⟨fun hp m a _ ho => (hp m a).word h (hs _ _) ho,
    fun hw _ _ _ => hw.partition h (pulses_field _ _)⟩

end Quench.Protocol
end
