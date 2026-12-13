module

public import Quench.Pairs.RegularVariation

/-!
# Inferring the energy dimension from four spins

If the two short pairs are a factor exp(d) closer than their distance
apart, the energy replacement determines their covariance with vanishing
relative error as d grows. Only the spin has an input scaling dimension.
The energy exponent and the normalization of the short pair are outputs.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Scales

/-- Functions of log distance. Here `spin` is the log of the spin
two-point function, `bond` half the log of the energy two-point function
and `coeff` the log of the unnormalised replacement coefficient. -/
structure Pairs where
  spin : ℝ → ℝ
  bond : ℝ → ℝ
  coeff : ℝ → ℝ
  shape : ℝ → ℝ
  cutoff : ℝ
  error : ℝ → ℝ
  x : ℝ
  ratio : ∀ t : ℝ, Increment spin t (-2 * x * t)
  decay : Tendsto error atTop (𝓝 0)
  close : ∀ d : ℝ, cutoff < d → ∀ᶠ z in scales d,
    |bond z.1 + coeff (z.1-z.2) - spin z.1 - shape d| ≤ error d

namespace Pairs

variable (P : Pairs)

/-- Comparing two four-point experiments with the same microscopic
length of the short pair cancels its unknown coefficient. -/
theorem common_pair (t d : ℝ) (hd : P.cutoff < d) (ht : P.cutoff < d+t) :
    ∀ᶠ z in scales t,
      |(P.bond (z.1+z.2) - P.bond z.1) -
         (P.spin (z.1+z.2) - P.spin z.1 + (P.shape (d+t) - P.shape d))| ≤
                       P.error (d+t) + P.error d := by
  have hs : Tendsto Prod.fst (scales t) atTop := tendsto_fst
  have hu : Tendsto Prod.snd (scales t) (𝓝 t) := tendsto_snd
  have h₁ := (hs.prodMk (tendsto_const_nhds (x := d))).eventually (P.close d hd)
  have h₂ := ((hs.atTop_add hu).prodMk ((tendsto_const_nhds (x := d)).add hu)).eventually
    (P.close (d+t) ht)
  filter_upwards [h₁,h₂] with z h h'
  rw [show z.1+z.2-(d+z.2) = z.1-d by ring] at h'
  rw [abs_le] at h h' ⊢
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2]

/-- No short-distance expansion for the four-spin limit is assumed. -/
theorem has_increment (t : ℝ) : ∃ a, Increment P.bond t a := by
  apply limit_of_approximation
  intro ε hε
  have he : Tendsto (fun d ↦ P.error (d+t) + P.error d) atTop (𝓝 0) := by
    simpa using (P.decay.comp (tendsto_id.atTop_add
      (tendsto_const_nhds (x := t)))).add P.decay
  obtain ⟨d, hd, ht, h⟩ := ((eventually_gt_atTop P.cutoff).and
    ((eventually_gt_atTop (P.cutoff-t)).and (he.eventually_le_const hε))).exists
  refine ⟨_,_,(P.ratio t).add_const (P.shape (d+t)-P.shape d), ?_⟩
  exact (P.common_pair t d hd (by linarith only [ht])).mono fun z hz ↦ hz.trans h

/-- The energy dimension is unique, with convergence on changing ratios. -/
theorem dimension : ∃! y : ℝ, ∀ t, Increment P.bond t (-y*t) := by
  choose f hf using P.has_increment
  have he := increments_linear hf
  refine ⟨-f 1,fun t ↦ ?_,fun y hy ↦ ?_⟩
  · rw [neg_neg, ← he t]
    exact hf t
  · have hu := tendsto_nhds_unique (hy 1).fixed (hf 1).fixed
    linarith


/-- The log of the dimensionless replacement coefficient. -/
def normalized (s : ℝ) : ℝ := P.coeff s + P.bond s - P.spin s

def comparison (d s : ℝ) : ℝ :=
  P.shape d - (P.bond (s+d) - P.bond s) + (P.spin (s+d) - P.spin s)

theorem comparison_bound (d : ℝ) (hd : P.cutoff < d) :
    ∀ᶠ s in atTop, |P.normalized s - P.comparison d s| ≤ P.error d := by
  have h := ((tendsto_id.atTop_add (tendsto_const_nhds (x := d))).prodMk
    (tendsto_const_nhds (x := d))).eventually (P.close d hd)
  filter_upwards [h] with s hs
  simp only [id, add_sub_cancel_right] at hs
  unfold normalized comparison
  convert hs using 2
  ring

theorem comparison_limit {y : ℝ} (hy : ∀ t, Increment P.bond t (-y*t)) (d : ℝ) :
    Tendsto (P.comparison d) atTop (𝓝 (P.shape d + (y-2*P.x)*d)) := by
  rw [show P.shape d + (y-2*P.x)*d = P.shape d - -y*d + -2*P.x*d by ring]
  exact ((tendsto_const_nhds (x := P.shape d)).sub (hy d).fixed).add (P.ratio d).fixed

theorem coefficient {y : ℝ} (hy : ∀ t, Increment P.bond t (-y*t)) :
    ∃ c, Tendsto P.normalized atTop (𝓝 c) := by
  apply limit_of_approximation
  intro ε hε
  obtain ⟨d,hd,h⟩ := ((eventually_gt_atTop P.cutoff).and
                        (P.decay.eventually_le_const hε)).exists
  exact ⟨_,_,P.comparison_limit hy d,
          (P.comparison_bound d hd).mono fun _ hz ↦ hz.trans h⟩

theorem shape_bound {y c : ℝ} (hy : ∀ t, Increment P.bond t (-y*t))
    (hc : Tendsto P.normalized atTop (𝓝 c)) (d : ℝ) (hd : P.cutoff < d) :
    |P.shape d + (y-2*P.x)*d - c| ≤ P.error d := by
  rw [abs_sub_comm]
  exact le_of_tendsto ((hc.sub (P.comparison_limit hy d)).abs) (P.comparison_bound d hd)

theorem shape_limit {y c : ℝ} (hy : ∀ t, Increment P.bond t (-y*t))
    (hc : Tendsto P.normalized atTop (𝓝 c)) :
    Tendsto (fun d ↦ P.shape d + (y-2*P.x)*d) atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_gt_atTop P.cutoff,P.decay.eventually (gt_mem_nhds hε)]
    with d hd h
  rw [Real.dist_eq]
  exact (P.shape_bound hy hc d hd).trans_lt h

theorem coefficient_increment {y c : ℝ} (hy : ∀ t, Increment P.bond t (-y*t))
    (hc : Tendsto P.normalized atTop (𝓝 c)) (t : ℝ) :
    Increment P.coeff t ((y-2*P.x)*t) := by
  have hs : Tendsto Prod.fst (scales t) atTop := tendsto_fst
  have hu : Tendsto Prod.snd (scales t) (𝓝 t) := tendsto_snd
  have hd := (hc.comp (hs.atTop_add hu)).sub (hc.comp hs)
  have hb := (hy t).move hs hu
  have hg := (P.ratio t).move hs hu
  unfold Increment
  rw [show (y-2*P.x)*t = (c-c) - (-y*t) + (-2*P.x*t) by ring]
  apply ((hd.sub hb).add hg).congr'
  filter_upwards with z
  simp only [Function.comp_apply, normalized]
  ring

/-- The energy dimension is strictly positive from a fixed-factor
contraction on the scale of log distances. -/
theorem dimension_pos {y : ℝ} (hy : ∀ t, Increment P.bond t (-y*t))
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η)
    (drop : ∀ᶠ a in atTop, P.bond (a+s) ≤ P.bond a - η) :
    0 < y := by
  have h : -y*s ≤ -η := le_of_tendsto (hy s).fixed
    (drop.mono fun a ha ↦ by linarith only [ha])
  by_contra! h'
  linarith [mul_nonpos_of_nonpos_of_nonneg h' hs.le]

/-- A short-pair limit with any prescribed slope and constant uniquely
identifies the scaling and amplitude of both bond and replacement. -/
theorem identify {u b : ℝ}
    (h : Tendsto (fun d ↦ P.shape d + u*d) atTop (𝓝 b)) :
    (∀ t, Increment P.bond t (-(u+2*P.x)*t)) ∧
    Tendsto P.normalized atTop (𝓝 b) ∧
    (∀ t, Increment P.coeff t (u*t)) := by
  obtain ⟨y,hy,_⟩ := P.dimension
  obtain ⟨c,hc⟩ := P.coefficient hy
  have h₀ := P.shape_limit hy hc
  have h₁ := h₀.sub h
  have he : y-2*P.x-u = 0 := by
    have h₂ := (h₁.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := 1)))).sub h₁
    have h₃ : Tendsto (fun _ : ℝ ↦ y-2*P.x-u) atTop (𝓝 ((c-b)-(c-b))) := by
      apply h₂.congr'
      filter_upwards with d
      simp only [Function.comp_apply, id]
      ring
    simpa using tendsto_nhds_unique tendsto_const_nhds h₃
  have hu : u = y-2*P.x := by linarith only [he]
  rw [hu] at h ⊢
  have hcb := tendsto_nhds_unique h h₀
  rw [sub_add_cancel, hcb]
  exact ⟨hy,hc,P.coefficient_increment hy hc⟩

/-- A four-spin covariance proportional to δ^(1/2) in the balanced
four-colour direction fixes the energy dimension to 1/2 and the
replacement power to 1/4. -/
theorem four_colours (hx : P.x = 1/8)
    (h : Tendsto (fun d ↦ P.shape d + (1/4)*d) atTop (𝓝 (-(Real.log 2)/2))) :
    (∀ t, Increment P.bond t (-(1/2)*t)) ∧
    Tendsto P.normalized atTop (𝓝 (-(Real.log 2)/2)) ∧
    (∀ t, Increment P.coeff t ((1/4)*t)) := by
  have p := P.identify h
  rw [show (1:ℝ)/4 + 2*P.x = 1/2 by rw [hx]; ring] at p
  exact p

end Pairs

end Quench.Scales
end
