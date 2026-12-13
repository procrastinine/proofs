module

public import Quench.Response.WindowPower

/-!
# Recovering windowed responses from a dense set of observations

At any weighted spectral limit, convergence of the lattice response on
a dense set in signed time and momentum determines all sufficiently
wide window readings.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ContDiff

namespace Quench

def DenseQuench {ι : Type*} (ν : ι → Measure Lab) (N : ι → ℝ) (l : Filter ι)
    (x γ A : ℝ) : Prop :=
  Dense {y : ℝ × ℝ | Tendsto (fun i => latticeLoss (ν i) (N i) y) l
    (𝓝 (A * curve x γ y.1 y.2))}

/-- A single window can be chosen for any bounded observation interval,
with an arbitrarily large region of unit transmission. -/
def SameWindows (μ σ : Measure Lab) : Prop :=
  ∀ U M : ℝ, 0 ≤ U → ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    (∀ X, |X| ≤ M → χ X = 1) ∧ ∀ κ s : ℝ, |s| ≤ U → endpoint μ χ (κ,s) = endpoint σ χ (κ,s)

variable {μ σ : Measure Lab} {w : Lab → ℝ} {χ : ℝ → ℝ}

theorem windowWeight_integrable (hi : Integrable w μ) (he : windowWeight ≤ w) :
    Integrable windowWeight μ := hi.mono' windowWeight_positive.continuous.aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (windowWeight_positive.pos _).le];exact he q)

theorem endpoint_continuous (hi : Integrable windowWeight μ)
    (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) : Continuous (endpoint μ χ) := by
  obtain ⟨C,hC,hb⟩ := packet_bound hs hk
  let f (y : ℝ × ℝ) := 2 * (C * (1+|y.1|)^2 * (2+|y.2|))
  have hf : Continuous f := by unfold f; fun_prop
  have hc := endpointProbe_continuous hs.continuous hk
  refine continuous_iff_continuousAt.mpr fun y => continuousAt_of_dominated
    (F := endpointProbe χ) (.of_forall fun z => (show Continuous (endpointProbe χ z) from
      hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ (hi.const_mul (f y+1)) (ae_of_all _ fun q => ?_)
  · filter_upwards [hf.continuousAt.eventually_lt continuousAt_const (lt_add_one (f y))] with z hz
    exact ae_of_all _ fun q => (endpointProbe_bound hC hb z q).trans
      (mul_le_mul_of_nonneg_right hz.le (windowWeight_positive.pos q).le)
  · exact (hc.comp (show Continuous (fun z : ℝ × ℝ => (z,q)) by fun_prop)).continuousAt

variable {ι : Type*} {l l' : Filter ι} {ν : ι → Measure Lab} {N : ι → ℝ}
  {x γ A B b c V : ℝ}

theorem QuenchLimit.dense (h : QuenchLimit ν N l x γ A) : DenseQuench ν N l x γ A :=
  fun y => subset_closure ((h {y} isCompact_singleton).tendsto_at (mem_singleton _))

theorem DenseQuench.mono (h : DenseQuench ν N l x γ A) (hl : l' ≤ l) :
    DenseQuench ν N l' x γ A := Dense.mono (fun _ hy => Tendsto.mono_left hy hl) h

theorem SamplingScale.mono (h : SamplingScale ν N l) (hl : l' ≤ l) :
    SamplingScale ν N l' := ⟨h.pos,h.zone,h.growth.mono_left hl⟩

theorem WeightedLimit.windowReading [l.NeBot] [∀ i, IsFiniteMeasure (ν i)]
    (h : WeightedLimit ν l w μ) (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V)
    (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hb : ∀ X, 0 ≤ χ X ∧ χ X ≤ 1)
    {U : ℝ} (hχ : ∀ X, |X| ≤ 2*V*U + 2 → χ X = 1) (y : ℝ × ℝ) (hy : |y.2| ≤ U) :
    Tendsto (fun i => latticeLoss (ν i) (N i) y) l (𝓝 (Quench.endpoint μ χ y)) := by
  obtain ⟨i₀,_⟩ := (eventually_true (f := l)).exists
  have ht' := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b c (hp i₀).rate).comp ht
  have hu : Tendsto (fun i => (N i)⁻¹ * (B * (N i)^b * Real.exp (-c*N i) * U * expSeries c))
      l (𝓝 0) := by
    simpa only [Function.comp_def,mul_assoc,zero_mul,mul_zero] using
      (tendsto_inv_atTop_zero.comp ht).mul (((ht'.const_mul B).mul_const U).mul_const (expSeries c))
  have hl : Tendsto (fun i => latticeLoss (ν i) (N i) y - Quench.latticeEndpoint (ν i) (N i) χ y)
      l (𝓝 0) := squeeze_zero_norm' (.of_forall fun i => (hp i).window_error hk hb hχ y hy) hu
  obtain ⟨C,hC,hb'⟩ := packet_bound hs hk
  have hd : Tendsto (fun i => Quench.latticeEndpoint (ν i) (N i) χ y - Quench.endpoint (ν i) χ y) l
      (𝓝 0) := by
    refine squeeze_zero_norm' (.of_forall fun i => latticeEndpoint_error (hn.pos i)
      (hn.zone i) hs hk hC hb' y) ?_
    simpa only [mul_zero] using hn.growth.const_mul (2*C*(1+|y.1|)^2*|y.2| * aliasMass)
  have hf : Tendsto (fun i => Quench.endpoint (ν i) χ y) l (𝓝 (Quench.endpoint μ χ y)) :=
    h.integrals hw (endpointProbe_controlled hs hk he y)
  simpa only [sub_add_cancel,zero_add] using hl.add (hd.add hf)

theorem WeightedLimit.sameWindows [l.NeBot] [∀ i, IsFiniteMeasure (ν i)]
    (h : WeightedLimit ν l w μ) (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V)
    (hd : DenseQuench ν N l x γ A) (hγ : |γ| ≤ 1) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A) :
    SameWindows μ (continuum γ x A) := by
  intro U M hU
  obtain ⟨i₀,_⟩ := (eventually_true (f := l)).exists
  have hV := (hp i₀).speed
  let r := max M (max (2*V*(U+1)+2) ((1+|γ|)*(U+1)))
  have hr : 0 < r := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans (le_max_right _ _))
  let ψ : ContDiffBump (0:ℝ) := ⟨r,r+1,hr,lt_add_one _⟩
  have hψ (X : ℝ) (hX : |X| ≤ r) : ψ X = 1 := by
    apply ψ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hX
  have hk := ψ.hasCompactSupport
  have hs : ContDiff ℝ ∞ ψ := ψ.contDiff
  refine ⟨ψ,hs,hk,fun X hX => hψ _ (hX.trans (le_max_left _ _)),fun κ s hs' => ?_⟩
  let H := {y : ℝ × ℝ | Tendsto (fun i => latticeLoss (ν i) (N i) y) l
    (𝓝 (A * curve x γ y.1 y.2))}
  have hi := continuum_window hγ hx hx' A
  have ha := endpoint_continuous (windowWeight_integrable h.limiting he) hs hk
  have hb := endpoint_continuous hi hs hk
  have : (𝓝[H] (κ,s)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd (κ,s))
  refine tendsto_nhds_unique_of_eventuallyEq (ha.continuousWithinAt (s := H) (x := (κ,s)))
    (hb.continuousWithinAt (s := H) (x := (κ,s))) ?_
  have hv : ∀ᶠ y : ℝ × ℝ in 𝓝[H] (κ,s), |y.2| < U + 1 :=
    ((continuous_snd.abs.continuousAt.eventually_lt continuousAt_const
      (hs'.trans_lt (lt_add_one U))) : ∀ᶠ y : ℝ × ℝ in 𝓝 (κ,s), |y.2| < U+1).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hv] with y hy hy'
  have hf := h.windowReading hw he hn ht hp hs hk (fun _ => ⟨ψ.nonneg,ψ.le_one⟩)
    (fun X hX => hψ _ (hX.trans ((le_max_left _ _).trans (le_max_right _ _)))) y hy'.le
  have hc : CoversCone ψ γ y.2 := fun X hX => hψ _
    ((hX.trans (mul_le_mul_of_nonneg_left hy'.le (by positivity))).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  exact (tendsto_nhds_unique hf hy).trans (endpoint_continuum hx hx' hA hs.continuous hk hc
    ((endpointProbe_controlled hs hk (le_refl windowWeight) y).integrable hi)).symm

end Quench
end
