module

public import Kpz.Profile.WaveUniformOrder

/-!
# Obstruction to matching two Fourier modes

When both analytic curves start at their strict maximum, a simultaneous
match at frequencies in a fixed ratio can only persist down to arbitrarily
small frequencies if a common dilation identifies the entire curves.
Only the comparison curve needs a gap below one at infinity.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour

structure Curve (F : ℝ → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ F univ
  zero : F 0 = 1
  strict : ∀ t : ℝ, 0 < t → F t < 1

variable {F W : ℝ → ℝ} {U : ℕ → ℝ → ℝ} {b : ℝ}

def DistantGap (W : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∀ᶠ x in atTop, W x ≤ c

theorem distantGap_of_vanish (ht : Tendsto W atTop (𝓝 0)) : DistantGap W :=
  ⟨1/2, by norm_num, (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).mono
    fun _ hx => hx.le⟩

theorem Curve.continuous (h : Curve F) : Continuous F :=
  continuousOn_univ.mp h.analytic.continuousOn

theorem Curve.away (h : Curve W) (ht : DistantGap W) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, c < 1 ∧ ∀ x : ℝ, ε ≤ x → W x ≤ c := by
  obtain ⟨c, hc, ht⟩ := ht
  obtain ⟨M, hM⟩ := eventually_atTop.mp ht
  let T := max ε M
  obtain ⟨x, hx, hx'⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show ε ≤ T from le_max_left ..)) h.continuous.continuousOn
  refine ⟨max (W x) c, max_lt (h.strict _ (he.trans_le hx.1)) hc, fun y hy => ?_⟩
  rcases le_total y T with h'|h'
  · exact le_max_of_le_left (hx' ⟨hy, h'⟩)
  · exact le_max_of_le_right (hM y ((le_max_right _ _).trans h'))

theorem Curve.near (h : Curve W) (ht : DistantGap W) {u : ℕ → ℝ}
    (hp : ∀ n, 0 < u n) (hu : Tendsto (fun n => W (u n)) atTop (𝓝 1)) :
    Tendsto u atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_, Eventually.of_forall hp⟩
  intro ε he
  obtain ⟨c, hc, hc'⟩ := h.away ht he
  filter_upwards [hu.eventually_const_lt hc] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (hp n)]
  exact lt_of_not_ge fun hu' => hn.not_ge (hc' _ hu')

private theorem Curve.factor (h : Curve F) :
    ∃ n g, Factor (fun x => 1 - F x) n g := by
  refine factor_of_not_zero (analyticAt_const.sub (h.analytic 0 (mem_univ _))) ?_
  intro he
  obtain ⟨x, hx, hx'⟩ := (eventually_mem_nhdsWithin.and
    (he.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  exact (sub_pos.mpr (h.strict x hx)).ne' hx'

private theorem Curve.root (h : Curve F) {n : ℕ} {g : ℝ → ℝ}
    (hf : Factor (fun x => 1 - F x) n g) :
    n ≠ 0 ∧ ∃ r : ℝ → ℝ, AnalyticAt ℝ r 0 ∧ r 0 = 0 ∧ 0 < deriv r 0 ∧
      ∀ᶠ x in 𝓝[>] 0, 0 < r x ∧ 1 - F x = (r x)^n :=
  hf.root (by simp [h.zero]) (eventually_mem_nhdsWithin.mono fun x hx => sub_pos.mpr (h.strict x hx))

private theorem dilate_right {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0)) (hb : 0 < b) :
    Tendsto (fun n => b*u n) atTop (𝓝[>] 0) := by
  obtain ⟨ht, he⟩ := tendsto_nhdsWithin_iff.mp hu
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, he.mono fun _ hx => mul_pos hb hx⟩
  simpa only [mul_zero] using ht.const_mul b

/-- Simultaneous matches force proportionality of the two arguments,
even if the analytic functions have degenerate maxima at zero. -/
theorem Curve.matching (hf : Curve F) (hw : Curve W) (hb : 1 < b)
    {k t : ℕ → ℝ} (hk : Tendsto k atTop (𝓝[>] 0)) (ht : Tendsto t atTop (𝓝[>] 0))
    (he : ∀ n, F (k n) = W (t n)) (hm : ∀ n, F (b*k n) = W (b*t n)) :
    ∃ a : ℝ, 0 < a ∧ F = fun x => W (a*x) := by
  obtain ⟨m, f, h₁⟩ := hf.factor
  obtain ⟨n, g, h₂⟩ := hw.factor
  have hmn : m = n := by
    apply (pow_right_strictMono₀ hb).injective
    refine tendsto_nhds_unique ((h₁.ratio b).comp hk) (((h₂.ratio b).comp ht).congr ?_)
    intro i
    simp only [Function.comp_apply, he i, hm i]
  subst m
  obtain ⟨hn, r, hr, hr₀, _, hF⟩ := hf.root h₁
  obtain ⟨_, s, hs, hs₀, hd, hW⟩ := hw.root h₂
  let ψ := hs.hasStrictDerivAt.localInverse _ _ _ hd.ne' ∘ r
  have hψ : AnalyticAt ℝ ψ 0 :=
    (hs.analyticAt_localInverse hd.ne').comp_of_eq hr (hr₀.trans hs₀.symm)
  have hp {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0))
      (h : ∀ i, F (u i) = W (v i)) : ∀ᶠ i in atTop, ψ (u i) = v i := by
    filter_upwards [hu.eventually hF, hv.eventually hW,
      (hv.mono_right nhdsWithin_le_nhds).eventually
        (hs.hasStrictDerivAt.eventually_left_inverse hd.ne')] with i h₃ h₄ h₅
    have he' : r (u i) = s (v i) := (pow_left_inj₀ h₃.1.le h₄.1.le hn).mp
      (by rw [← h₃.2, ← h₄.2, h i])
    exact (congrArg _ he').trans h₅
  have hp' := hp hk ht he
  have hb' := zero_lt_one.trans hb
  have hel : ∃ᶠ x in 𝓝[>] 0, ψ (b*x) = b*ψ x := by
    refine hk.frequently (Eventually.frequently ?_)
    filter_upwards [hp', hp (dilate_right hk hb') (dilate_right ht hb') hm] with i h₃ h₄
    rw [h₃, h₄]
  let a := deriv ψ 0
  have ht' : ∀ᶠ i in atTop, t i = a * k i := by
    filter_upwards [hp', (hk.mono_right nhdsWithin_le_nhds).eventually
      (scaling_rigidity hψ hb hel)] with i h₃ h₄
    exact h₃.symm.trans h₄
  obtain ⟨i, hi, hi', hi''⟩ := (ht'.and
    ((tendsto_nhdsWithin_iff.mp hk).2.and (tendsto_nhdsWithin_iff.mp ht).2)).exists
  have ha : 0 < a := pos_of_mul_pos_left (hi ▸ (show 0 < t i from hi'')) (le_of_lt hi')
  refine ⟨a, ha, hf.analytic.eq_of_frequently_eq (z₀ := 0) ?_ ?_⟩
  · intro x _
    exact (hw.analytic _ (mem_univ _)).comp
      (show AnalyticAt ℝ (fun y => a*y) x from analyticAt_const.mul analyticAt_id)
  · refine (hk.mono_right (nhdsGT_le_nhdsNE _)).frequently (Eventually.frequently ?_)
    filter_upwards [ht'] with j hj
    exact (he j).trans (congrArg W hj)

theorem Curve.no_matches (hf : Curve F) (hw : Curve W) (ht : DistantGap W)
    (hb : 1 < b) (hne : ∀ a : ℝ, 0 < a → ∃ x : ℝ, 0 < x ∧ F x ≠ W (a*x)) :
    ∀ᶠ k in 𝓝[>] 0, ∀ t : ℝ, 0 < t → F k ≠ W t ∨ F (b*k) ≠ W (b*t) := by
  by_contra h
  have hh := not_eventually.mp h
  push Not at hh
  obtain ⟨k, hk, he⟩ := exists_seq_forall_of_frequently hh
  choose t hp h₁ h₂ using he
  have hu : Tendsto (fun n => W (t n)) atTop (𝓝 1) := by
    rw [← hf.zero]
    exact ((hf.continuous.tendsto 0).comp
      (hk.mono_right nhdsWithin_le_nhds)).congr fun n => h₁ n
  obtain ⟨a, ha, hd⟩ := hf.matching hw hb hk (hw.near ht hp hu) h₁ h₂
  obtain ⟨x, _, hx⟩ := hne a ha
  exact hx (congrFun hd x)

theorem Curve.gap (hf : Curve F) (hw : Curve W) (ht : DistantGap W)
    (hb : 1 < b) (hne : ∀ a : ℝ, 0 < a → ∃ x : ℝ, 0 < x ∧ F x ≠ W (a*x)) :
    ∀ᶠ k in 𝓝[>] 0, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → δ ≤ max |F k - W t| |F (b*k) - W (b*t)| := by
  obtain ⟨c, hc, hc'⟩ := hw.away ht zero_lt_one
  filter_upwards [hf.no_matches hw ht hb hne, eventually_mem_nhdsWithin,
    ((hf.continuous.tendsto 0).eventually_const_lt
      (hc.trans_eq hf.zero.symm)).filter_mono nhdsWithin_le_nhds] with k hk hk' hk''
  let Φ := fun t => max |F k - W t| |F (b*k) - W (b*t)|
  have hw' := hw.continuous
  have hΦ : Continuous Φ := by unfold Φ; fun_prop
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hΦ.continuousOn
  have hx' : 0 < Φ x := by
    rcases hx.1.eq_or_lt with he|hp
    · subst x
      exact lt_max_of_lt_left (abs_pos.mpr
        (sub_ne_zero.mpr ((hf.strict _ hk').ne.trans_eq hw.zero.symm)))
    rcases hk x hp with h|h
    · exact lt_max_of_lt_left (abs_pos.mpr (sub_ne_zero.mpr h))
    · exact lt_max_of_lt_right (abs_pos.mpr (sub_ne_zero.mpr h))
  refine ⟨min (Φ x) (F k - c), lt_min hx' (sub_pos.mpr hk''), fun t hp => ?_⟩
  rcases le_total t 1 with h|h
  · exact le_trans (min_le_left ..) (hmin ⟨hp,h⟩)
  · exact le_trans (min_le_right ..) (le_max_of_le_left
      ((sub_le_sub_left (hc' _ h) _).trans (le_abs_self _)))

/-- After taking the limit in colour, one can reject every fitted scale
using any fixed ratio of frequencies greater than one. Both frequencies
are independent of the fitted scale and the number of colours. -/
theorem Curve.two_frequency (hf : Curve F) (hw : Curve W) (ht : DistantGap W)
    (hb : 1 < b) (hne : ∀ a : ℝ, 0 < a → ∃ x : ℝ, 0 < x ∧ F x ≠ W (a*x))
    (hU : ∀ k : ℝ, 0 < k → Tendsto (fun d => U d k) atTop (𝓝 (F k))) :
    ∀ᶠ k in 𝓝[>] 0, ∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
      δ ≤ ⨅ a : Ioi (0:ℝ), max |U d k - W (a*k)| |U d (b*k) - W (a*(b*k))| := by
  filter_upwards [hf.gap hw ht hb hne, eventually_mem_nhdsWithin] with k hg hk
  obtain ⟨δ, hδ, hd⟩ := hg
  have hk' : 0 < b*k := mul_pos (zero_lt_one.trans hb) hk
  have hi : Nonempty (Ioi (0:ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  refine ⟨δ/2, half_pos hδ, eventually_atTop.mp ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hU k hk) _ (half_pos hδ),
    Metric.tendsto_nhds.mp (hU _ hk') _ (half_pos hδ)] with d h₁ h₂
  refine le_ciInf fun a => ?_
  rw [Real.dist_eq, abs_sub_comm] at h₁ h₂
  have ha := hd (a*k) (mul_nonneg a.property.le (le_of_lt hk))
  rw [mul_left_comm b (a:ℝ) k] at ha
  rcases le_max_iff.mp ha with h|h
  · refine le_max_of_le_left ?_
    linarith only [h, h₁, abs_sub_le (F k) (U d k) (W (a*k))]
  · refine le_max_of_le_right ?_
    linarith only [h, h₂, abs_sub_le (F (b*k)) (U d (b*k)) (W (a*(b*k)))]

end Kpz.Profile.UniformColour
