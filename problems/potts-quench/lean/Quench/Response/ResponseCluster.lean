module

public import Quench.Response.SpatialConverse

/-!
# Responses of general spectral limits

No homogeneity, equilibrium calibration or threshold is needed here.
Every weighted cluster spectrum gives a continuous signed-time response,
computed on each bounded observation interval with any sufficiently wide
spatial window.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff

namespace Quench

def ResponseLimit {ι : Type*} (ν : ι → Measure Lab) (N : ι → ℝ) (l : Filter ι)
    (L : ℝ × ℝ → ℂ) : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K → TendstoUniformlyOn (fun i => latticeLoss (ν i) (N i)) L l K

def WindowFormula (μ : Measure Lab) (V : ℝ) (L : ℝ × ℝ → ℂ) : Prop :=
  ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ X, 0 ≤ χ X ∧ χ X ≤ 1) →
    ∀ y : ℝ × ℝ, (∀ X, |X| ≤ 2*V*|y.2| + 2 → χ X = 1) → L y = endpoint μ χ y

variable {μ σ : Measure Lab} {V V' : ℝ} {L G : ℝ × ℝ → ℂ}

theorem wide_window (r : ℝ) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    (∀ X, 0 ≤ χ X ∧ χ X ≤ 1) ∧ ∀ X, |X| ≤ r → χ X = 1 := by
  let R := |r|+1
  let ψ : ContDiffBump (0:ℝ) := ⟨R,R+1,by unfold R;positivity,lt_add_one _⟩
  refine ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,fun _ => ⟨ψ.nonneg,ψ.le_one⟩,fun X hX => ?_⟩
  apply ψ.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
  exact hX.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem WindowFormula.continuous (h : WindowFormula μ V L) (hi : Integrable windowWeight μ) :
    Continuous L := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  let r (z : ℝ × ℝ) := 2*V*|z.2| + 2
  have hc : Continuous r := by unfold r;fun_prop
  obtain ⟨χ,hs,hk,hb,hr⟩ := wide_window (r y+1)
  refine (endpoint_continuous hi hs hk).continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (lt_add_one (r y))] with z hz
  exact h χ hs hk hb z (fun X hX => hr X (hX.trans hz.le))

theorem WindowFormula.sameWindows (h : WindowFormula μ V L) (h' : WindowFormula σ V' L)
    (hv : 0 ≤ V) (hv' : 0 ≤ V') : SameWindows μ σ := by
  intro U M _
  obtain ⟨χ,hs,hk,hb,hr⟩ := wide_window (max M (max (2*V*U+2) (2*V'*U+2)))
  refine ⟨χ,hs,hk,fun X hX => hr X (hX.trans (le_max_left _ _)),fun κ s ht => ?_⟩
  refine (h χ hs hk hb (κ,s) (fun X hX => hr X (hX.trans ?_))).symm.trans
    (h' χ hs hk hb (κ,s) (fun X hX => hr X (hX.trans ?_)))
  · exact (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl).trans
      ((le_max_right _ _).trans (le_max_right _ _))

theorem endpoint_eq_of_odd (hi : Integrable windowWeight μ) (hj : Integrable windowWeight σ)
    (he : μ + σ.map Neg.neg = σ + μ.map Neg.neg)
    {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (y : ℝ × ℝ) :
    endpoint μ χ y = endpoint σ χ y := by
  have h := congrArg (fun ν : Measure Lab => ∫ q, halfProbe χ y.1 y.2 q ∂ν) he
  rw [integral_add_measure (halfProbe_integrable hi hs hk _ _)
    (halfProbe_integrable (reflected_window hj) hs hk _ _),
    integral_add_measure (halfProbe_integrable hj hs hk _ _)
    (halfProbe_integrable (reflected_window hi) hs hk _ _)] at h
  rw [endpoint_split hi hs hk y.1 y.2,endpoint_split hj hs hk y.1 y.2]
  congr 1
  linear_combination h

/-- Equality of the whole response is equivalent to equality of the odd spectra. -/
theorem WindowFormula.eq_iff (h : WindowFormula μ V L) (h' : WindowFormula σ V' G)
    (hv : 0 ≤ V) (hv' : 0 ≤ V') (hi : Integrable windowWeight μ) (hj : Integrable windowWeight σ) :
    L = G ↔ μ + σ.map Neg.neg = σ + μ.map Neg.neg := by
  constructor
  · rintro rfl
    exact (h.sameWindows h' hv hv').odd hi hj
  intro he
  ext1 y
  obtain ⟨χ,hs,hk,hb,hr⟩ := wide_window (max (2*V*|y.2| + 2) (2*V'*|y.2| + 2))
  rw [h _ hs hk hb y (fun X hX => hr X (hX.trans (le_max_left _ _))),
    h' _ hs hk hb y (fun X hX => hr X (hX.trans (le_max_right _ _)))]
  exact endpoint_eq_of_odd hi hj he hs hk y

variable {ι : Type*} {l l' : Filter ι} {ν : ι → Measure Lab} {N : ι → ℝ}
  {w : Lab → ℝ} {B b c : ℝ}

theorem ResponseLimit.at (h : ResponseLimit ν N l L) (y : ℝ × ℝ) :
    Tendsto (fun i => latticeLoss (ν i) (N i) y) l (𝓝 (L y)) :=
  (h {y} isCompact_singleton).tendsto_at (mem_singleton _)

theorem ResponseLimit.mono (h : ResponseLimit ν N l L) (hl : l' ≤ l) :
    ResponseLimit ν N l' L := by
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun ε hε => (Metric.tendstoUniformlyOn_iff.mp (h K hK) ε hε).filter_mono hl

variable [l.NeBot] [∀ i, IsFiniteMeasure (ν i)]

theorem WeightedLimit.formula (h : WeightedLimit ν l w μ) (hw : PositiveWeight w)
    (he : windowWeight ≤ w) (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V) :
    ∃ L : ℝ × ℝ → ℂ, WindowFormula μ V L := by
  have hf (y : ℝ × ℝ) : ∃ z : ℂ, Tendsto (fun i => latticeLoss (ν i) (N i) y) l (𝓝 z) := by
    obtain ⟨χ,hs,hk,hb,hχ⟩ := wide_window (2*V*|y.2| + 2)
    exact ⟨_,h.windowReading hw he hn ht hp hs hk hb hχ y le_rfl⟩
  choose L hL using hf
  exact ⟨L,fun χ hs hk hb y hχ => tendsto_nhds_unique (hL y)
    (h.windowReading hw he hn ht hp hs hk hb hχ y le_rfl)⟩

theorem WeightedLimit.readings (h : WeightedLimit ν l w μ) (hw : PositiveWeight w)
    (he : windowWeight ≤ w) (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V) (hf : WindowFormula μ V L) :
    ResponseLimit ν N l L := by
  intro K hK
  obtain ⟨i₀,_⟩ := (eventually_true (f := l)).exists
  obtain ⟨U,hU⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
  have hu (y : ℝ × ℝ) (hy : y ∈ K) : |y.2| ≤ U := hU _ hy
  obtain ⟨χ,hs,hk,hb,hχ⟩ := wide_window (2*V*U+2)
  have hV := (hp i₀).speed
  have ha : TendstoUniformlyOn (fun i => Quench.endpoint (ν i) χ) L l K := by
    refine (h.endpoint hw he hs hk hK).congr_right (fun y hy => ?_)
    exact (hf χ hs hk hb y (fun X hX => hχ _ (hX.trans
      (add_le_add (mul_le_mul_of_nonneg_left (hu y hy) (by positivity)) le_rfl)))).symm
  obtain ⟨D,hD,hd⟩ := packet_bound hs hk
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn (fun y => 2 * D * (1+|y.1|)^2 * |y.2| * aliasMass) K by fun_prop)
  have h₁ := hn.growth.const_mul M
  rw [mul_zero] at h₁
  have h₂ : TendstoUniformlyOn (fun i => Quench.latticeEndpoint (ν i) (N i) χ) L l K := by
    refine uniform_approximation ha ?_ h₁
    intro i y hy
    exact (latticeEndpoint_error (hn.pos i) (hn.zone i) hs hk hD hd y).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM y hy)) (by positivity))
  have ht' := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b c (hp i₀).rate).comp ht
  have h₃ : Tendsto (fun i => (N i)⁻¹ * (B * (N i)^b * Real.exp (-c*N i) * U * expSeries c))
      l (𝓝 0) := by
    simpa only [Function.comp_def,mul_assoc,zero_mul,mul_zero] using
      (tendsto_inv_atTop_zero.comp ht).mul (((ht'.const_mul B).mul_const U).mul_const (expSeries c))
  exact uniform_approximation h₂ (fun i y hy => (hp i).window_error hk hb hχ y (hu y hy)) h₃

end Quench
end
