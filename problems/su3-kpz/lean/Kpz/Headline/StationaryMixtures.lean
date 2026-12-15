import Kpz.Headline.TraceStationary

/-!
# Two fixed measurements rule out mixtures of stationary widths

For a law μ of spatial displacements, changing the width to b changes the
height at x to the mean of |x - b y|. We allow any independent random width
with finite mean, including zero. The comparison needs just two values of
the original height, so the same test applies to every law with those values.
-/

noncomputable section

open Set Filter Matrix MeasureTheory
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.Schur.Rectangle Kpz.Profile.Painleve

universe u

/-- The second measurement is at the same point for every dimension and
every choice of widths. Its exact decimal value is 1.742679313848006. -/
def mixturePoint : ℝ := 2 * (871339656924003 / 1000000000000000)

/-- Only these two mean distances are specified. -/
structure StationarySamples (μ : Measure ℝ) : Prop where
  zero : (∫ y, |y| ∂μ) = stationaryHeight 0
  inner : (∫ y, |testPoint - y| ∂μ) = stationaryHeight testPoint

variable {μ : Measure ℝ}

/-- The nonzero sample at the origin already implies a finite first moment. -/
theorem StationarySamples.integrable (h : StationarySamples μ) :
    Integrable (fun y : ℝ => y) μ := by
  rw [← integrable_norm_iff (by fun_prop)]
  simp only [Real.norm_eq_abs]
  by_contra hn
  have hz := h.zero
  rw [integral_undef hn] at hz
  linarith only [hz,(abs_le.mp (KpzZero.height (stationaryHeight_spec le_rfl))).1]

variable {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω} {b : Ω → ℝ}

/-- First average over the common displacement law, then over the width. -/
def mixtureHeight (μ : Measure ℝ) (ν : Measure Ω) (b : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, ∫ y, |x - b ω * y| ∂μ ∂ν

theorem mixtureHeight_zero (hb : ∀ᵐ ω ∂ν, 0 ≤ b ω) :
    mixtureHeight μ ν b 0 = (∫ ω, b ω ∂ν) * ∫ y, |y| ∂μ := by
  rw [mixtureHeight, ← integral_mul_const]
  refine integral_congr_ae (hb.mono fun ω hω => ?_)
  simp only [zero_sub,abs_neg,abs_mul,abs_of_nonneg hω,integral_const_mul]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- At every displacement, averaging widths can only increase the height
relative to using the mean width. -/
theorem mixtureHeight_mean (hy : Integrable (fun y : ℝ => y) μ)
    (hi : Integrable b ν) (x : ℝ) :
    (∫ y, |x - (∫ ω, b ω ∂ν) * y| ∂μ) ≤ mixtureHeight μ ν b x := by
  have h : Integrable (Function.uncurry (fun ω y => |x - b ω * y|)) (ν.prod μ) :=
    ((integrable_const x).sub (hi.mul_prod hy)).abs
  rw [mixtureHeight,integral_integral_swap h]
  apply integral_mono ((integrable_const x).sub (hy.const_mul _)).abs h.integral_prod_right
  intro y
  have ht := abs_integral_le_integral_abs (μ := ν) (f := fun ω => x - b ω * y)
  rw [integral_sub (integrable_const _) (hi.mul_const _),integral_mul_const,
    integral_const, probReal_univ, one_smul] at ht
  exact ht

/-- The discrepancy at the origin pays for changing the mean width to
any specified nonnegative width c. -/
theorem mixtureHeight_compare (hy : Integrable (fun y : ℝ => y) μ)
    (hi : Integrable b ν) (hb : ∀ᵐ ω ∂ν, 0 ≤ b ω) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    c * (∫ y, |x - y| ∂μ) ≤
      mixtureHeight μ ν b (c*x) + |mixtureHeight μ ν b 0 - c * ∫ y, |y| ∂μ| := by
  let m := ∫ ω, b ω ∂ν
  have ht := mixtureHeight_mean hy hi (c*x)
  rw [mixtureHeight_zero hb,← sub_mul,abs_mul,abs_of_nonneg
    (integral_nonneg (μ := μ) (fun y => abs_nonneg y))]
  refine le_trans ?_ (add_le_add_left ht _)
  have ha : Integrable (fun y => |c*x - m*y|) μ :=
    ((integrable_const _).sub (hy.const_mul _)).abs
  have he : Integrable (fun y => |m-c| * |y|) μ := hy.abs.const_mul _
  rw [← integral_const_mul,← integral_const_mul,← integral_add ha he]
  apply integral_mono (((integrable_const _).sub hy).abs.const_mul _) (ha.add he)
  intro y
  change c * |x-y| ≤ |c*x - m*y| + |m-c| * |y|
  simpa only [← mul_sub,abs_mul,abs_of_nonneg hc,← sub_mul]
    using abs_sub_le (c*x) (m*y) (c*y)


/-- A one-sided gap at the second location suffices, even if the
measurement at zero errs in the other direction. -/
def MixtureGap (H : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], StationarySamples μ →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (b : Ω → ℝ), Integrable b ν → (∀ᵐ ω ∂ν, 0 ≤ b ω) →
      δ < |H 0 - mixtureHeight μ ν b 0| + mixtureHeight μ ν b mixturePoint - H mixturePoint

private theorem mixturePoint_mem : mixturePoint ∈ Icc (0:ℝ) 1.8 := by
  norm_num [mixturePoint]

private theorem colour_at_mixturePoint : colour mixturePoint ≤ 1.9384516161965 := by
  have ht := colour_integral mixturePoint_mem
  unfold mixturePoint at ht ⊢
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  linarith only [(abs_le.mp (ColourInner.height ht)).2]

/-- The two certified stationary samples are evaluated at one fixed
dilation. Their inequality uses no assumption on the measured height
outside the two locations. -/
theorem CloseToColour.mixture_gap {H : ℝ → ℝ} (hg : CloseToColour H) :
    MixtureGap.{u} H 0.000151 := by
  intro μ _ hm Ω _ ν _ b hi hb
  let c := mixturePoint / testPoint
  have hp : 0 < testPoint := by norm_num [testPoint]
  have hc : 0 ≤ c := div_nonneg mixturePoint_mem.1 hp.le
  have hl := mixtureHeight_compare hm.integrable hi hb hc testPoint
  rw [hm.inner,hm.zero,show c*testPoint = mixturePoint from div_mul_cancel₀ _ hp.ne'] at hl
  have h₀ := abs_le.mp (KpzZero.height (stationaryHeight_spec le_rfl))
  have h₁ := abs_le.mp (KpzInner.height (stationaryHeight_spec hp.le))
  have ha := abs_le.mp (hg 0 (by norm_num))
  have hw := (abs_le.mp (hg _ mixturePoint_mem)).2
  have hj : 0.000151 + H mixturePoint + |H 0 - c * stationaryHeight 0| <
      c * stationaryHeight testPoint := by
    rw [add_comm, ← lt_sub_iff_add_lt,abs_lt]
    have hd := colour_at_mixturePoint
    unfold c mixturePoint testPoint at ⊢
    unfold mixturePoint at hw hd
    constructor <;> linarith only [h₀.1,h₀.2,h₁.1,ha.1,ha.2,hw,origin.1,origin.2,
      hd]
  have ht := abs_sub_le (mixtureHeight μ ν b 0) (H 0) (c * stationaryHeight 0)
  rw [abs_sub_comm (mixtureHeight μ ν b 0) (H 0)] at ht
  linarith only [ht,hj,hl]

/-- A small error at just the two test points preserves a uniform strict
gap for all mixing distributions. -/
theorem MixtureGap.stable {H G : ℝ → ℝ} (hg : MixtureGap.{u} H 0.000151)
    (h₀ : |G 0 - H 0| ≤ 0.0000005) (hw : |G mixturePoint - H mixturePoint| ≤ 0.0000005) :
    MixtureGap.{u} G 0.00015 := by
  intro μ _ hm Ω _ ν _ b hi hb
  have ht := abs_sub_le (H 0) (G 0) (mixtureHeight μ ν b 0)
  rw [abs_sub_comm (H 0) (G 0)] at ht
  linarith only [ht,h₀,(abs_le.mp hw).2,hg μ hm ν b hi hb]

variable {d : ℕ}

/-- The same limit and the same two sampling points work for all nonzero
traceless Hermitian charges. The width law can vary with the chain and
the time because the gap is uniform over all such laws. -/
theorem exchange_stationary_mixture_gap (hd : 10^250 ≤ d) :
    ∃ (c : ℝ → ℤ → ℝ) (H : ℝ → ℝ),
      (∀ x : ℝ, Tendsto (fun N : ℝ => ∑' j : ℤ, |x-(j:ℝ)/N^2| * c (N^3) j)
        atTop (𝓝 (H x))) ∧
      MixtureGap.{u} H 0.000151 ∧
      (∀ᶠ N : ℝ in atTop, MixtureGap.{u} (height c N) 0.00015) ∧
      ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
        Thermodynamic q c ∧
        (∀ n : ℝ → ℕ, (∀ᶠ N : ℝ in atTop, 128*N^3 ≤ n N) → ∀ x,
          Tendsto (fun N => finiteMoment q (n N) N x) atTop (𝓝 (H x))) ∧
        ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → MixtureGap.{u} (finiteMoment q n N) 0.00015 := by
  have hl := Threshold.of_nat hd
  have hd' := Static.Family.dimension hl
  let : NeZero d := ⟨by omega⟩
  let : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨B,hB⟩ := Static.Family.timed
  have m := B.model d hd'
  obtain ⟨c,H,hc,_,_,ht⟩ := hB.stationary hd
  have hq := (ht _ m.hermitian m.nonzero m.traceless).1
  have hlim (x : ℝ) : Tendsto (fun N => height c N x) atTop (𝓝 (H x)) :=
    (hc x).congr' (.of_forall fun N => (hq.height_eq hd' m.hermitian m.traceless N x).symm)
  have he : H = fun x => (B.D d).limitNorm x^2 :=
    funext fun x => tendsto_nhds_unique (hlim x) (hB.height_tendsto hd' hq x)
  have hg : MixtureGap.{u} H 0.000151 := by
    rw [he]
    exact (CloseToColour.of_measurement hB.effective hl).mixture_gap
  have hnear (x : ℝ) : ∀ᶠ N : ℝ in atTop, |height c N x - H x| < 0.00000025 := by
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (hlim x) 0.00000025 (by norm_num))
  refine ⟨c,H,hc,hg,?_,?_⟩
  · filter_upwards [hnear 0,hnear mixturePoint] with N h₀ hw
    exact hg.stable (by linarith only [h₀]) (by linarith only [hw])
  · intro q hh hn htq
    obtain ⟨ha,hf,_⟩ := ht q hh hn htq
    refine ⟨ha,hf,?_⟩
    filter_upwards [hnear 0,hnear mixturePoint,
      ha.finite_moment hd' hh hn htq (by norm_num : (0:ℝ) ≤ 1.8)
        (show (0:ℝ) < 0.00000025 by norm_num)] with N h₀ hw hf
    intro n hn'
    have e (x : ℝ) (hx : |x| ≤ 1.8) (he : |height c N x - H x| < 0.00000025) :
        |finiteMoment q n N x - H x| ≤ 0.0000005 := by
      refine (abs_sub_le _ (height c N x) _).trans ?_
      linarith only [he,hf n hn' x hx]
    exact hg.stable (e 0 (by norm_num) h₀) (e _ (by norm_num [mixturePoint]) hw)

/-- On late open chains the inequality holds at zero and at the fixed
point above even when the distribution of widths is chosen after both
measurements. -/
theorem exchange_finite_mixture_gap (hd : 10^250 ≤ d)
    {q : Matrix (Fin d) (Fin d) ℂ} (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], StationarySamples μ →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
          (b : Ω → ℝ), Integrable b ν → (∀ᵐ ω ∂ν, 0 ≤ b ω) →
          0.00015 < |finiteMoment q n N 0 - mixtureHeight μ ν b 0| +
            mixtureHeight μ ν b mixturePoint - finiteMoment q n N mixturePoint := by
  obtain ⟨_,_,_,_,_,h⟩ := exchange_stationary_mixture_gap.{u} hd
  exact (h q hh hn ht).2.2


end Kpz.Headline
