import Kpz.Profile.WaveUniformCertificate
import Kpz.Profile.WaveUniformSeparation
import Kpz.Profile.WaveUniformLength
import Kpz.Profile.WaveUniformCentre
import Kpz.Profile.WaveUniformJoint
import Kpz.Profile.WaveUniformModes

/-!
# An explicit dimension and a band of separating frequencies

The inputs distinguish the finite-cut estimates, the identification of
the cut limit with the physical variance, and the numerical enclosures of
the two comparison shapes. There is no assumption on the discrepancy at
finite colour, or on a rate in the infinite-colour length limit.
-/

noncomputable section

open Real Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour

open Painleve

open Kpz.Setting Kpz.Transport Matrix

namespace Certificate

variable {f w g : ℝ → ℝ} {A K : ℝ} {d : ℕ}
variable {S : ℕ → Type*} [∀ m, MeasurableSpace (S m)]
  {D : ∀ m, Cut (S m)} {Z : ℝ → ℝ → ℝ}


/-- The finite length required to approximate the variance of the
exchange profile. All hypotheses on the cut are stated at the
dimension under consideration. -/
theorem exchange_height {Ω : Type*} [MeasurableSpace Ω] {X : Cut Ω}
    (hd : 2 ≤ d) [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hs : ScaleLaw X) (hp : Clock.Data X d)
    (hj : ∀ g μ, StrongLimit q g → FrequencyLaw g μ → Clock.JointImage X μ) :
    ∃ (g : ℝ → ℝ) (μ : ProbabilityMeasure ℝ), StrongLimit q g ∧ FrequencyLaw g μ ∧
      (∀ x, X.limitNorm x ^ 2 = Step.variance g x) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (⨆ x : ℝ, |Clock.finiteHeight X (Clock.stepSize d ε) x - Step.variance g x|) < ε) ∧
      (d ≤ 4 →
        (⨆ x : ℝ, |Clock.finiteHeight X (5/(10^36*d)) x - Step.variance g x|) < 1/10^6) := by
  obtain ⟨g,μ,hg,hμ,_⟩ := exchange_frequency hd hH h0 ht
  have h := hj g μ hg hμ
  have he := hg.even hd hH h0 ht
  have hi := hg.integrable hd hH h0 ht
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨g,μ,hg,hμ,fun x => (h.height hμ he hi x).2,
    fun _ hε h₁ => h.tolerance hs hp hd' hμ he hi hε h₁,
    fun h₄ => h.four hs hp hd' (by exact_mod_cast h₄) hμ he hi⟩

lemma normalized_variance (h : 0 ≤ Step.variance g 0) :
    normalized (Step.variance g) = gamma g (7*gamma g 0/5) / gamma g 0 := by
  simp only [Step.variance, abs_zero, zero_add] at h
  simp only [normalized, Step.variance, abs_zero, zero_add,
    abs_of_nonneg (by positivity : 0 ≤ 7*gamma g 0/5), add_sub_cancel_left]

/-- The short interval alone excludes every positive fitted scale.
The physical inputs are only needed at the chosen dimension. -/
theorem Effective.reject (h : Effective D Z) (hd : Large (d:ℝ))
    (hF : Shape f) (hf : ∀ y, 0 ≤ f y)
    (ha : 1.24477 ≤ potential f 1 0) (hb : potential f 1 0 ≤ 1.245)
    (hc : normalized (potential f 1) ≤ 0.157275766)
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : 0 < potential w 1 0)
    (hl : 0.159887609 ≤ normalized (potential w 1))
    (hz : ∀ x ∈ Icc (0:ℝ) 1.8, Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 (potential f 1 x)))
    (he : Function.Even g) (hi : Integrable g)
    (hp : ∀ x, (D d).limitNorm x ^ 2 = Step.variance g x)
    (a : ℝ) (hpos : 0 < a) : ∃ p, response g p ≠ cosine w (a*p) := by
  by_contra! hfit
  exact h.exclusion hd hF hf ha hb hc hW hw hk hl hz a hpos
    (fun x => (hp x).trans (hW.variance_of_response hw he hi hfit x))

/-- The two intervals and the normalized covariance use successively
stronger thresholds on the dimension. -/
structure Separation (d : ℕ) (f w g : ℝ → ℝ) : Prop where
  reject : ∀ a : ℝ, 0 < a → ∃ p, response g p ≠ cosine w (a*p)
  short : (⨆ x : Icc (-1.8:ℝ) 1.8, |Step.variance g x.val - potential f 1 x.val|) ≤ 0.00155
  wide : 10^(400:ℕ) ≤ d →
    (⨆ x : Icc (-5:ℝ) 5, |Step.variance g x.val - potential f 1 x.val|) ≤ (d:ℝ)^(-(1/64:ℝ))
  fourier : 10^(400:ℕ) ≤ d →
    1/2000 < ⨅ a : Ioi (0:ℝ), ⨆ p : band, |response g p.val - cosine w (a.val*p.val)|
  covariance : 10^(768:ℕ) ≤ d →
    0.157275765 < gamma g (7*gamma g 0/5) / gamma g 0 ∧
      gamma g (7*gamma g 0/5) / gamma g 0 < 0.157275766

private lemma symmetric_height (hF : Shape f) {ε M : ℝ} (hm : 0 ≤ M)
    (he : ∀ x ∈ Icc 0 M, |Step.variance g x - potential f 1 x| ≤ ε) :
    (⨆ x : Icc (-M) M, |Step.variance g x.val - potential f 1 x.val|) ≤ ε := by
  have : Nonempty (Icc (-M) M) := ⟨⟨0,by simpa using hm⟩⟩
  refine ciSup_le fun x => ?_
  have hx := he |x.val| ⟨abs_nonneg _,abs_le.mpr x.property⟩
  rcases le_total 0 x.val with hp|hp
  · rwa [abs_of_nonneg hp] at hx
  rwa [abs_of_nonpos hp, Step.variance_even g, hF.potential_even] at hx

theorem Effective.separation (h : Effective D Z) (hd : Large (d:ℝ))
    (hF : Shape f) (hf : ∀ y, 0 ≤ f y) (hW : Shape w) (hw : ∀ y, 0 ≤ w y)
    (ha : 1.24477 ≤ potential f 1 0) (hb : potential f 1 0 ≤ 1.245)
    (h₁ : 0.1572757655 ≤ normalized (potential f 1))
    (h₂ : normalized (potential f 1) ≤ 0.1572757657)
    (hk : 0 < potential w 1 0)
    (h₃ : 0.159887609 ≤ normalized (potential w 1))
    (h₄ : (potential w 1 (4*potential w 1 0) - 4*potential w 1 0) /
      potential w 1 0 ≤ 0.000144)
    (hz : ∀ x ∈ Icc (0:ℝ) 5, Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 (potential f 1 x)))
    (hg : Quotient g) (hR : ∀ p, |response g p| ≤ 1)
    (he : ∀ x, (D d).limitNorm x ^ 2 = Step.variance g x) : Separation d f w g := by
  have hA : 1 ≤ potential f 1 0 := by linarith only [ha]
  have hp := zero_lt_one.trans_le hA
  have hz' := fun x (hx : x ∈ Icc (0:ℝ) 1.8) =>
    hz x ⟨hx.1,by linarith only [hx.2]⟩
  have hv (hd' : Wide (d:ℝ)) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 5) :
      |Step.variance g x - potential f 1 x| ≤ radius d := by
    rw [← he x]
    exact h.wide hd' hx (hz x hx) (potential_nonneg hf _ _)
      (potential_upper hF hf hp hb hx)
  refine ⟨h.reject hd hF hf ha hb (h₂.trans (by norm_num)) hW hw hk h₃ hz' hg.even hg.integrable he,
    symmetric_height hF (by norm_num) ?_,
    fun hd' => symmetric_height hF (by norm_num) (hv (Threshold.of_nat hd')),?_,?_⟩
  · intro x hx
    rw [← he]
    exact h.short_heights hd hF hf ha hb hz' x hx
  · intro hn
    have hd' : Wide (d:ℝ) := Threshold.of_nat hn
    have hV : Values f w (potential f 1 0) (potential w 1 0) :=
      ⟨rfl,rfl,hA,hb,hk,h₂.trans (by norm_num),h₃,h₄⟩
    refine hV.fourier hF hf hW hw hg hR ?_
    obtain ⟨hx,hy,_⟩ := points hA hb
    intro x hx'
    have hxs : x ∈ Icc (0:ℝ) 5 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl|rfl|rfl
      · simp
      · exact hx
      · exact hy
    exact (hv hd' x hxs).trans (hd'.radius_bound.trans (by norm_num))
  · intro hn
    have hd' : Precise (d:ℝ) := Threshold.of_nat hn
    have h₀ : 0 ≤ Step.variance g 0 := (he 0) ▸ sq_nonneg _
    rw [← normalized_variance h₀]
    exact ratio_bounds hA hb rfl h₁ h₂ (hF.potential_lipschitz hf (integrable_of_height hp) 1)
      (fun x hx => (hv (hd'.weaken (by decide)) x hx).trans
        (hd'.radius_bound.trans (by norm_num)))

/-- Apply the test to the physical exchange profile at a fixed finite
colour. The identification with the cut is a joint image formula at
that dimension. -/
theorem Effective.exchange (h : Effective D Z) (hd : 10 ^ (250 : ℕ) ≤ d)
    [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hF : Shape f) (hf : ∀ y, 0 ≤ f y) (hW : Shape w) (hw : ∀ y, 0 ≤ w y)
    (ha : 1.24477 ≤ potential f 1 0) (hb : potential f 1 0 ≤ 1.245)
    (h₁ : 0.1572757655 ≤ normalized (potential f 1))
    (h₂ : normalized (potential f 1) ≤ 0.1572757657)
    (hk : 0 < potential w 1 0)
    (h₃ : 0.159887609 ≤ normalized (potential w 1))
    (h₄ : (potential w 1 (4*potential w 1 0) - 4*potential w 1 0) /
      potential w 1 0 ≤ 0.000144)
    (hz : ∀ x ∈ Icc (0:ℝ) 5, Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 (potential f 1 x)))
    (hj : ∀ g μ, StrongLimit q g → FrequencyLaw g μ → Clock.JointImage (D d) μ) :
    ∃ (g : ℝ → ℝ) (μ : ProbabilityMeasure ℝ), StrongLimit q g ∧ FrequencyLaw g μ ∧
      Separation d f w g := by
  have hl : Large (d:ℝ) := Threshold.of_nat hd
  have hd' : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [hl.ten])
  obtain ⟨g,μ,hg,hμ,_⟩ := exchange_frequency hd' hH h0 ht
  have hq : Quotient g := ⟨hg.continuous.measurable, hg.integrable hd' hH h0 ht,
    hg.even hd' hH h0 ht, hg.nonneg, (Nonlinear.fraction_formula hg hd' hH h0 ht hμ).1⟩
  exact ⟨g,μ,hg,hμ,h.separation hl hF hf hW hw ha hb h₁ h₂ hk h₃ h₄ hz hq
    (hg.response_bounds hd' hH h0 ht)
    (fun x => ((hj g μ hg hμ).height hμ hq.even hq.integrable x).2)⟩

end Certificate

end Kpz.Profile.UniformColour
