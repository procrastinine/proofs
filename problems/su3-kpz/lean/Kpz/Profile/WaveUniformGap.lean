module

public import Kpz.Profile.WaveUniformComparison

/-!
# Finitely many frequencies suffice to separate all fitted widths

For two distinct Fourier curves, continuity lets us choose a rational
frequency at which they differ. A single such test works for very
small and very large widths, since both curves start at one and tend
to zero. Compactness gives a finite collection of tests for the remaining
widths. The resulting separation is stable under pointwise convergence.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour

def FiniteGap (F W : ℝ → ℝ) : Prop :=
  ∃ S : Finset ℚ, (∀ q ∈ S, 0 < (q:ℝ)) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ a : ℝ, 0 < a → ∃ q ∈ S, δ ≤ |F q - W (a*q)|

def EventualGap (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ) : Prop :=
  ∃ S : Finset ℚ, (∀ q ∈ S, 0 < (q:ℝ)) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ d in atTop, ∀ a : ℝ, 0 < a → ∃ q ∈ S, δ ≤ |F d q - W (a*q)|

variable {F W : ℝ → ℝ} {U : ℕ → ℝ → ℝ}

private lemma intermediate_probe (hc : Continuous F) (hz : F 0 = 1)
    (ht : Tendsto F atTop (𝓝 0)) :
    ∃ q : ℚ, 0 < (q:ℝ) ∧ (1:ℝ)/3 < F q ∧ F q < 2/3 := by
  obtain ⟨b,hb,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2))).exists
  obtain ⟨x,hx,hy⟩ := intermediate_value_Icc' hb.le hc.continuousOn
    (show (1:ℝ)/2 ∈ Icc (F b) (F 0) from ⟨he.le,by rw [hz]; norm_num⟩)
  have hx' : 0 < x := lt_of_le_of_ne hx.1 (by intro h; rw [← h,hz] at hy; norm_num at hy)
  exact Rat.denseRange_cast.exists_mem_open (isOpen_Ioi.inter (isOpen_Ioo.preimage hc))
    ⟨x,hx',by simp [hy]; norm_num⟩

private lemma probe_extremes (hc : Continuous F) (hz : F 0 = 1)
    (ht : Tendsto F atTop (𝓝 0)) (hc' : Continuous W) (hz' : W 0 = 1)
    (ht' : Tendsto W atTop (𝓝 0)) :
    ∃ q : ℚ, 0 < (q:ℝ) ∧ ∃ m M : ℝ, 0 < m ∧
      ∀ a : ℝ, 0 < a → a ∉ Icc m M → 1/6 < |F q - W (a*q)| := by
  obtain ⟨q,hq,h₁,h₂⟩ := intermediate_probe hc hz ht
  have hu := (hc'.tendsto 0).eventually_const_lt (by rw [hz']; norm_num : (5:ℝ)/6 < W 0)
  obtain ⟨m,hm,h₃⟩ := Metric.eventually_nhds_iff.mp hu
  obtain ⟨M,h₄⟩ := eventually_atTop.mp ((ht'.comp (tendsto_id.atTop_mul_const hq)).eventually_lt_const
    (by norm_num : (0:ℝ)<1/6))
  refine ⟨q,hq,m/q,M,by positivity,fun a ha hd => ?_⟩
  rcases lt_or_ge a (m/q) with h|h
  · have h₅ := h₃ (y:=a*q) (by
      rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
      exact (lt_div_iff₀ hq).mp h)
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  have h₅ : W (a*q) < 1/6 := h₄ a (le_of_lt (lt_of_not_ge fun h' => hd ⟨h,h'⟩))
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem finite_gap (hc : Continuous F) (hz : F 0 = 1)
    (ht : Tendsto F atTop (𝓝 0)) (hc' : Continuous W) (hz' : W 0 = 1)
    (ht' : Tendsto W atTop (𝓝 0))
    (hne : ∀ a : ℝ, 0 < a → ∃ k : ℝ, 0 < k ∧ F k ≠ W (a*k)) :
    FiniteGap F W := by
  classical
  obtain ⟨q,hq,m,M,hm,hout⟩ := probe_extremes hc hz ht hc' hz' ht'
  let I := {i : ℚ × ℝ // 0 < (i.1:ℝ) ∧ 0 < i.2}
  let V : I → Set ℝ := fun i => {a | i.val.2 < |F i.val.1 - W (a*i.val.1)|}
  have ho (i : I) : IsOpen (V i) := isOpen_lt continuous_const (by fun_prop)
  have hsub : Icc m M ⊆ ⋃ i, V i := by
    intro a ha
    obtain ⟨x,hx,he⟩ := hne a (hm.trans_le ha.1)
    obtain ⟨r,hr,h₁⟩ := Rat.denseRange_cast.exists_mem_open
      ((isOpen_Ioi (a:=(0:ℝ))).inter (isOpen_ne_fun hc (hc'.comp (continuous_const.mul
        continuous_id)))) (s := {y : ℝ | 0 < y} ∩ {y : ℝ | F y ≠ W (a*y)}) ⟨x,hx,he⟩
    have h₂ := abs_pos.mpr (sub_ne_zero.mpr h₁)
    exact Set.mem_iUnion.mpr ⟨⟨(r,|F r - W (a*r)|/2),hr,half_pos h₂⟩,half_lt_self h₂⟩
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover V ho hsub
  let i₀ : I := ⟨(q,1/6),hq,by norm_num⟩
  let T := insert i₀ S
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image T (fun i => i.val.2) ⟨i₀,Finset.mem_insert_self ..⟩
  refine ⟨T.image (fun i => i.val.1),?_,i.val.2,i.property.2,fun a ha => ?_⟩
  · intro r hr
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
    exact j.property.1
  have htest : ∃ j ∈ T, a ∈ V j := by
    by_cases h : a ∈ Icc m M
    · obtain ⟨j,hj,he⟩ := Set.mem_iUnion₂.mp (hS h)
      exact ⟨j,Finset.mem_insert_of_mem hj,he⟩
    exact ⟨i₀,Finset.mem_insert_self ..,hout a ha h⟩
  obtain ⟨j,hj,he⟩ := htest
  exact ⟨j.val.1,Finset.mem_image_of_mem _ hj,(hi j hj).trans (le_of_lt he)⟩

theorem FiniteGap.stable (hg : FiniteGap F W)
    (ht : ∀ q : ℚ, 0 < (q:ℝ) → Tendsto (fun d => U d q) atTop (𝓝 (F q))) :
    EventualGap U W := by
  obtain ⟨S,hS,δ,hd,hg⟩ := hg
  refine ⟨S,hS,δ/2,half_pos hd,?_⟩
  have hh : ∀ᶠ d in atTop, ∀ q ∈ S, dist (U d q) (F q) < δ/2 :=
    (eventually_all_finset S).mpr fun q hq => Metric.tendsto_nhds.mp
      (ht q (hS q hq)) _ (half_pos hd)
  filter_upwards [hh] with d h
  intro a ha
  obtain ⟨q,hq,he⟩ := hg a ha
  refine ⟨q,hq,?_⟩
  have hq' := h q hq
  rw [Real.dist_eq,abs_sub_comm] at hq'
  linarith only [he,hq',abs_sub_le (F q) (U d q) (W (a*q))]

theorem EventualGap.interval (hg : EventualGap U W) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ a : ℝ, 0 < a →
      ∃ k ∈ Icc (0:ℝ) K, δ ≤ |U d k - W (a*k)| := by
  obtain ⟨S,hS,δ,hδ,hg⟩ := hg
  obtain ⟨d₀,hd⟩ := eventually_atTop.mp hg
  obtain ⟨q,hq,_⟩ := hd d₀ le_rfl _ zero_lt_one
  obtain ⟨r,hr,hb⟩ := Finset.exists_max_image S (fun x => (x:ℝ)) ⟨q,hq⟩
  refine ⟨r,δ,hS r hr,hδ,d₀,fun d h a ha => ?_⟩
  obtain ⟨k,hk,he⟩ := hd d h a ha
  exact ⟨k,⟨(hS k hk).le,hb k hk⟩,he⟩

end Kpz.Profile.UniformColour
