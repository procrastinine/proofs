module

public import Kpz.Profile.WaveSchurCaps
public import Kpz.Profile.WaveSchurMixedDensity
public import Kpz.Profile.WaveSchurTilt

/-!
# Differentiating a profile evaluated along a moving edge

The edge variable and the tilt can vary together. A mean value argument
reduces their joint derivative to a derivative at fixed edge and a
continuous family of edge derivatives. It also treats a removable
singularity of the tilt derivative at zero.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Kpz.Profile.Painleve.Evolution

private lemma secant {f d : ℝ → ℝ} {a : ℝ} (hf : Continuous f)
    (hd : ∀ x, x ≠ a → HasDerivAt f (d x) x) (b : ℝ) :
    ∃ c ∈ Icc (min a b) (max a b), f b - f a = d c * (b-a) := by
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f d h hf.continuousOn
      (fun x hx => hd x hx.1.ne')
    rw [min_eq_left h.le,max_eq_right h.le]
    exact ⟨c,⟨hc.1.le,hc.2.le⟩,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
  · subst b
    exact ⟨a,by simp,by simp⟩
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f d h hf.continuousOn
    (fun x hx => hd x hx.2.ne)
  rw [min_eq_right h.le,max_eq_left h.le]
  refine ⟨c,⟨hc.1.le,hc.2.le⟩,?_⟩
  linear_combination (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he

private lemma intermediate {a b : ℝ} {g c : ℝ → ℝ} (hg : Tendsto g (𝓝 a) (𝓝 b))
    (hc : ∀ x, c x ∈ Icc (min b (g x)) (max b (g x))) :
    Tendsto c (𝓝 a) (𝓝 b) := by
  have h₁ := (tendsto_const_nhds (x:=b)).min hg
  have h₂ := (tendsto_const_nhds (x:=b)).max hg
  rw [min_self] at h₁
  rw [max_self] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
    (fun i => (hc i).1) (fun i => (hc i).2)

lemma removable {f d : ℝ → ℝ} {a : ℝ} (hf : Continuous f) (hd : Continuous d)
    (h : ∀ x, x ≠ a → HasDerivAt f (d x) x) : HasDerivAt f (d a) a := by
  choose c hc he using secant hf h
  have ht := (hd.tendsto a).comp (intermediate (g:=id) (a:=a) tendsto_id hc)
  rw [hasDerivAt_iff_tendsto_slope]
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Function.comp_apply,slope_def_field,he,mul_div_cancel_right₀]
  exact sub_ne_zero.mpr hx

lemma along {f d : ℝ → ℝ → ℝ} {y s : ℝ → ℝ} {a dy ds df : ℝ}
    (hy : HasDerivAt y dy a) (hs : HasDerivAt s ds a)
    (hf : HasDerivAt (fun u => f u (s a)) df (y a))
    (he : ∀ u v, HasDerivAt (f u) (d u v) v)
    (hc : Continuous (Function.uncurry d)) :
    HasDerivAt (fun x => f (y x) (s x)) (df*dy + d (y a) (s a)*ds) a := by
  choose c hc' he' using fun x : ℝ =>
    secant (f:=f (y x)) (d:=d (y x)) (a:=s a)
      (continuous_iff_continuousAt.mpr (fun v => (he _ v).continuousAt))
      (fun v _ => he _ v) (s x)
  have ht := (hc.tendsto (y a,s a)).comp
    (hy.continuousAt.tendsto.prodMk_nhds (intermediate hs.continuousAt.tendsto hc'))
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hf.comp a hy).tendsto_slope.add
    ((ht.mono_left nhdsWithin_le_nhds).mul hs.tendsto_slope)).congr' ?_
  filter_upwards with x
  simp only [slope_def_field,Function.comp_apply,Function.uncurry_apply_pair]
  rw [← mul_div_assoc,← he']
  ring

/-- Separate continuity suffices for a function which increases in its
second argument. -/
lemma continuous_of_increasing {f : ℝ → ℝ → ℝ}
    (hs : ∀ y, Continuous (f y)) (hy : ∀ s, Continuous (fun y => f y s))
    (hm : ∀ y, Monotone (f y)) : Continuous (Function.uncurry f) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a,b⟩
  rw [ContinuousAt,tendsto_order]
  constructor
  · intro z hz
    have ht := ((hs a).tendsto b).mono_left (nhdsWithin_le_nhds (s:=Iio b))
    obtain ⟨c,hc,hc'⟩ := ((ht.eventually_const_lt hz).and self_mem_nhdsWithin).exists
    have hx := (hy c).tendsto a
    have ha : Tendsto Prod.fst (𝓝 (a,b)) (𝓝 a) := continuous_fst.tendsto _
    have hb : Tendsto Prod.snd (𝓝 (a,b)) (𝓝 b) := continuous_snd.tendsto _
    filter_upwards [(hx.comp ha).eventually_const_lt hc,hb.eventually_const_lt hc']
      with p hp hp' using hp.trans_le (hm p.1 hp'.le)
  intro z hz
  have ht := ((hs a).tendsto b).mono_left (nhdsWithin_le_nhds (s:=Ioi b))
  obtain ⟨c,hc,hc'⟩ := ((ht.eventually_lt_const hz).and self_mem_nhdsWithin).exists
  have hx := (hy c).tendsto a
  have ha : Tendsto Prod.fst (𝓝 (a,b)) (𝓝 a) := continuous_fst.tendsto _
  have hb : Tendsto Prod.snd (𝓝 (a,b)) (𝓝 b) := continuous_snd.tendsto _
  filter_upwards [(hx.comp ha).eventually_lt_const hc,hb.eventually_lt_const hc']
    with p hp hp' using (hm p.1 hp'.le).trans_lt hp

end Kpz.Profile.Painleve.Evolution
