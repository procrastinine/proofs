module

public import Kpz.Profile.WaveSchurTilt

/-!
# Uniform convergence on compact sets of sites and offsets

A sequence of bad points would have a cluster point. At each point,
sample the purported limit to increasing precision on another mesh.
The two sequences then have the same limiting site and offset, so
the uniqueness argument for moving offsets forces agreement.
-/

@[expose] public section

noncomputable section

open Set Real Filter
open scoped Topology

namespace Kpz.Profile.Schur

/-- Continuous convergence of the samples gives a common mesh threshold
even when no regularity of the limit has been assumed. -/
lemma compact_limit {β : Type*} [PseudoMetricSpace β]
    (f : Mesh → ℕ → ℝ → β) (g : ℝ → ℝ → β)
    (hl : ∀ (A : Zoom ℕ) (s y : ℝ) (n : ℕ → ℕ) (R : Ray A y), 0 ≤ y → A.Track s n →
      Tendsto (fun j => f (A.grid j) (n j) (R.t j)) A.U (𝓝 (g s y)))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ M : Mesh, M.h < δ → ∀ (i : ℕ) (t : ℝ), 0 ≤ t →
      (M.s i, M.tilt t) ∈ K → dist (f M i t) (g (M.s i) (M.tilt t)) < ε := by
  by_contra! h
  let r := fun i : ℕ => 1/((i:ℝ)+1)
  have hr (i) : 0 < r i := by unfold r; positivity
  choose M hm n t ht hk he using fun j : ℕ => h (r j) (hr j)
  let W := Ultrafilter.of (atTop : Filter ℕ)
  have hr' : Tendsto r W (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le atTop)
  let A : Zoom ℕ := ⟨W,M,squeeze_zero (fun j => (M j).pos.le) (fun j => (hm j).le) hr'⟩
  let s := fun i => (M i).s (n i)
  let y := fun i => (M i).tilt (t i)
  let z := fun i => (s i, y i)
  have hmem : K ∈ W.map z := by
    rw [Ultrafilter.mem_map]
    exact Filter.Eventually.of_forall hk
  obtain ⟨⟨a,b⟩,_,hz⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hK (W.map z) hmem
  have hz' : Tendsto z W (𝓝 (a,b)) := hz
  have hs : Tendsto s W (𝓝 a) := continuous_fst.continuousAt.tendsto.comp hz'
  have hy : Tendsto y W (𝓝 b) := continuous_snd.continuousAt.tendsto.comp hz'
  have hyp (i) : 0 ≤ y i := (M i).tilt_nonneg (ht i)
  have hb : 0 ≤ b := ge_of_tendsto hy (.of_forall hyp)
  have h₁ := hl A a b n ⟨t,ht,hy⟩ hb hs
  have ha (i) : ∃ j, (M j).h < r i ∧ dist (s i) ((M j).s (A.atSite (s i) j)) < r i ∧
      dist (f (M j) (A.atSite (s i) j) ((Ray.fixed A (hyp i)).t j)) (g (s i) (y i)) < r i := by
    have he := hl A _ _ _ (Ray.fixed A (hyp i)) (hyp i) (A.atSite_track (s i))
    apply Filter.Eventually.exists (f:=(W:Filter ℕ))
    filter_upwards [A.fine.eventually_lt_const (hr i),
      Metric.tendsto_nhds.mp (A.atSite_track (s i)) _ (hr i),
      Metric.tendsto_nhds.mp he _ (hr i)] with j hj hj' hj''
    exact ⟨hj, (dist_comm _ _).trans_lt hj', hj''⟩
  choose j hj hj' hj'' using ha
  let B : Zoom ℕ := ⟨W,fun i => M (j i),squeeze_zero (fun i => (M (j i)).pos.le)
    (fun i => (hj i).le) hr'⟩
  let R : Ray B b := {
    t := fun i => (Ray.fixed A (hyp i)).t (j i)
    nonneg := fun i => (Ray.fixed A (hyp i)).nonneg _
    limit := by
      refine hy.congr' (.of_forall fun i => ?_)
      have hp := (M (j i)).pos
      change y i = (M (j i)).tilt (y i * (M (j i)).h/2)
      unfold Mesh.tilt
      field_simp }
  have hn : B.Track a (fun i => A.atSite (s i) (j i)) :=
    hs.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => (hj' i).le) hr')
  have h₂ : Tendsto (fun i => g (s i) (y i)) W (𝓝 (g a b)) :=
    (hl B _ _ _ R hb hn).congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun i => (hj'' i).le) hr')
  have h₃ := h₁.dist h₂
  rw [dist_self] at h₃
  obtain ⟨i,hi⟩ := (h₃.eventually_lt_const hε).exists
  exact (he i).not_gt hi

open Painleve

theorem grid_limit {q v : ℝ → ℝ} (hq : HastingsMcLeod q v)
    {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ M : Mesh, M.h < δ → ∀ n : ℕ, M.s n ∈ K →
      |M.q n - q (M.s n)| < ε ∧ |M.q (n+1) - q (M.s n)| < ε ∧
        |M.v n - v (M.s n)| < ε := by
  let f := fun (M : Mesh) n (_ : ℝ) => (M.q n, M.q (n+1), M.v n)
  let g := fun s (_ : ℝ) => (q s, q s, v s)
  have hl (A : Zoom ℕ) (s y : ℝ) (n : ℕ → ℕ) (R : Ray A y) (_ : 0 ≤ y)
      (hn : A.Track s n) :
      Tendsto (fun j => f (A.grid j) (n j) (R.t j)) A.U (𝓝 (g s y)) := by
    have heq := A.solution.unique hq
    have hev : A.D s = v s := by
      have hd := A.first s
      rw [heq] at hd
      exact hd.unique (hq.first s)
    unfold g
    rw [← heq,← hev]
    exact (A.limits_q _ _ hn).prodMk_nhds ((A.limits_q _ _ hn.next).prodMk_nhds
      (A.limits_v _ _ hn))
  obtain ⟨δ,hδ,h⟩ := compact_limit f g hl (hK.prod (isCompact_singleton (x:=(0:ℝ)))) hε
  refine ⟨δ,hδ,fun M hm n hn => ?_⟩
  simpa only [f,g,Prod.dist_eq,max_lt_iff,Real.dist_eq] using
    h M hm n 0 le_rfl ⟨hn, by simp [Mesh.tilt]⟩

/-- The right tail bound passes to the limit for every exponential weight. -/
theorem right_limit {q v : ℝ → ℝ} (hq : HastingsMcLeod q v)
    {κ s : ℝ} (hk : 0 < κ) (hs : 0 ≤ s) :
    q s ≤ Mesh.rightCost κ * exp (-κ*s) := by
  let A := Rectangle.zoom (x:=0) (by norm_num) (Ultrafilter.of Rectangle.toward)
    (Ultrafilter.of_le Rectangle.toward)
  have ht := (A.atSite_track s).next
  have he := A.limits_q _ _ ht
  rw [A.solution.unique hq] at he
  have hh := A.fine.const_mul κ
  rw [mul_zero] at hh
  apply le_of_tendsto_of_tendsto he
    ((continuous_exp.continuousAt.tendsto.comp (ht.const_mul (-κ))).const_mul (Mesh.rightCost κ))
  filter_upwards [hh.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i hi
  rw [Function.comp_apply,neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  apply (A.grid i).right_bound hk hi.le
  let M := A.grid i
  have hp := M.pos
  have hu : 2*M.L+s/M.h < ↑(A.atSite s i)+1 := Nat.lt_floor_add_one _
  have hv := mul_lt_mul_of_pos_left hu hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at hv
  change 0 ≤ M.s (A.atSite s i + 1)
  rw [Mesh.s,Nat.cast_add,Nat.cast_one]
  linarith only [hs,hv]

end Kpz.Profile.Schur
