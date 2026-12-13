module

public import Quench.Response.CompactLimit

/-!
# Recovering the excitation threshold

Convergence on compact tests recovers the threshold at bounded momentum.
One additional positive heat reading that is exhausted by the limiting
spectrum extends this conclusion to every momentum at bounded energy.
No quantitative rate of approach to the cone is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace Quench

variable {ι : Type*} {l : Filter ι} {ν : ι → Measure Lab} {σ : Measure Lab}
  {γ ε M a x A : ℝ}

theorem continuum_inside (γ x A : ℝ) : ∀ᵐ q ∂continuum γ x A, inside γ q := by
  have hm : MeasurableSet {q | inside γ q} := by
    unfold inside
    exact measurableSet_le (by fun_prop) (by fun_prop)
  rw [continuum,ae_map_iff (laboratory_continuous _).aemeasurable hm]
  exact ae_of_all _ (inside_lab _)

theorem continuum_heat_integrable (hγ : |γ| < 1) (hx : 0 < x) (hx' : x < 2)
    (A : ℝ) (ha : 0 < a) : Integrable (heatProbe a) (continuum γ x A) := by
  have hm := (powerSpectrum_integrable hx hx').smul_measure (c := ENNReal.ofReal A)
    ENNReal.ofReal_ne_top
  have h₁ : 0 < 1+γ := by linarith [(abs_lt.mp hγ).1]
  have h₂ : 0 < 1-γ := by linarith [(abs_lt.mp hγ).2]
  rw [continuum,integrable_map_measure (by unfold heatProbe;fun_prop)
    (laboratory_continuous _).aemeasurable]
  simp only [Function.comp_def,heatProbe_laboratory hγ.le]
  exact heat_integrable hm (mul_pos ha h₁) (mul_pos ha h₂)

theorem continuum_heat (hγ : |γ| < 1) (hx : 0 < x) (hA : 0 ≤ A) (ha : 0 < a) :
    (∫ q, heatProbe a q ∂continuum γ x A) = A * ((1-γ^2) ^ (-x) * a ^ (-2*x)) := by
  obtain ⟨hr,hu⟩ := drift_positive hγ
  rw [continuum,heatProbe_integral hγ,autocorrelation_smul _ _ _ _ hA,
    autocorrelation_power hx hu (mul_pos ha hr),drift_power hγ x ha]

def belowCone (γ ε : ℝ) (q : Lab) :=
  max 0 (min 1 ((|q.1| - (q.2 - γ*q.1))/ε))

theorem belowCone_continuous (γ ε : ℝ) : Continuous (belowCone γ ε) := by
  unfold belowCone
  fun_prop

theorem belowCone_bounds (γ ε : ℝ) (q : Lab) : 0 ≤ belowCone γ ε q ∧ belowCone γ ε q ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem belowCone_zero (hε : 0 < ε) {q : Lab} (h : inside γ q) : belowCone γ ε q = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hε.le))

theorem belowCone_one (hε : 0 < ε) {q : Lab} (h : q.2 - γ*q.1 < |q.1| - ε) :
    belowCone γ ε q = 1 := by
  rw [belowCone,min_eq_left ((le_div_iff₀ hε).mpr (by linarith)),max_eq_right zero_le_one]

variable [∀ i, IsFiniteMeasure (ν i)]

theorem mass_vanishes {S : Set Lab} (hs : MeasurableSet S) {f : Lab → ℝ}
    (hi : ∀ i, Integrable f (ν i)) (hf : ∀ q, 0 ≤ f q)
    {c : ℝ} (hc : 0 < c) (hb : ∀ q ∈ S, c ≤ f q)
    (ht : Tendsto (fun i => ∫ q, f q ∂ν i) l (𝓝 0)) :
    Tendsto (fun i => ν i S) l (𝓝 0) := by
  have hu := (ENNReal.continuous_ofReal.tendsto _).comp (ht.div_const c)
  rw [zero_div,ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => zero_le) (fun i => ?_)
  have hle : (ν i).real S * c ≤ ∫ q, f q ∂ν i := by
    rw [← smul_eq_mul, ← integral_indicator_const _ hs]
    refine integral_mono ((integrable_const _).indicator hs) (hi i) (fun q => ?_)
    by_cases hq : q ∈ S
    · rw [indicator_of_mem hq];exact hb q hq
    · rw [indicator_of_notMem hq];exact hf q
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ν i) S)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hc).mpr hle)

theorem CompactLimit.threshold (h : CompactLimit ν l σ)
    (hs : ∀ᵐ q ∂σ, inside γ q) : Threshold ν l γ := by
  intro M ε _ hε
  let k := ⌈M⌉₊
  let f := fun q => compactCut k q * belowCone γ ε q
  have hc : Continuous f := (compactCut_continuous k).mul (belowCone_continuous γ ε)
  have hk : HasCompactSupport f := (compactCut_compact k).mul_right
  have he : (∫ q, f q ∂σ) = 0 := integral_eq_zero_of_ae
    (hs.mono fun q hq => by simp [f,belowCone_zero hε hq])
  have ht := h f hc hk
  rw [he] at ht
  refine mass_vanishes (excluded_open γ M ε).measurableSet
    (fun _ => hc.integrable_of_hasCompactSupport hk)
    (fun q => mul_nonneg (compactCut_bounds _ _).1 (belowCone_bounds _ _ _).1)
    zero_lt_one (fun q hq => ?_) ht
  have hnorm : ‖q‖ ≤ k := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (max_le hq.1.le hq.2.1.le).trans (Nat.le_ceil _)
  rw [show f q = compactCut k q * belowCone γ ε q from rfl,belowCone_one hε hq.2.2,
    compactCut,min_eq_left (by linarith),max_eq_right zero_le_one,mul_one]

theorem CompactLimit.full_threshold (h : CompactLimit ν l σ)
    (hs : ∀ᵐ q ∂σ, inside γ q) (ha : 0 < a) (hi : Integrable (heatProbe a) σ)
    (ht : Tendsto (fun i => ∫ q, heatProbe a q ∂ν i) l (𝓝 (∫ q, heatProbe a q ∂σ)))
    (M : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => ν i {q | |q.2| ≤ M ∧ q.2-γ*q.1 < |q.1|-ε}) l (𝓝 0) := by
  let g := fun q => belowCone γ ε q * heatProbe a q
  have hc : Continuous (heatProbe a) := by unfold heatProbe;fun_prop
  have hn (q) : 0 ≤ heatProbe a q := (Real.exp_pos _).le
  have hf (i) : Integrable (heatProbe a) (ν i) :=
    (heatProbe_controlled (le_refl timeWeight) ha).integrable
      (timeWeight_labWeight.integrable_finite _)
  have hg : Continuous g := (belowCone_continuous _ _).mul hc
  have h₁ (q) : 0 ≤ g q := mul_nonneg (belowCone_bounds _ _ _).1 (hn q)
  have h₂ (q) : g q ≤ heatProbe a q :=
    mul_le_of_le_one_left (hn q) (belowCone_bounds _ _ _).2
  have he : (∫ q, g q ∂σ) = 0 := integral_eq_zero_of_ae
    (hs.mono fun q hq => by simp [g,belowCone_zero hε hq])
  have hu := h.saturated hc hg h₁ h₂ hf hi ht
  rw [he] at hu
  have hm : MeasurableSet {q : Lab | |q.2| ≤ M ∧ q.2-γ*q.1 < |q.1|-ε} :=
    (measurableSet_le (f := fun q : Lab => |q.2|) (g := fun _ => M)
      (by fun_prop) measurable_const).inter (measurableSet_lt
        (f := fun q : Lab => q.2-γ*q.1) (g := fun q => |q.1|-ε) (by fun_prop) (by fun_prop))
  refine mass_vanishes hm (fun i => (hf i).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (h₁ q)];exact h₂ q)) h₁
    (Real.exp_pos (-a*M)) (fun q hq => ?_) hu
  unfold g
  rw [belowCone_one hε hq.2,one_mul,heatProbe,Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left hq.1 (neg_nonpos.mpr ha.le)

theorem CompactLimit.softThreshold {νs : ℕ → Measure Lab} [∀ i, IsFiniteMeasure (νs i)]
    (h : CompactLimit νs atTop (continuum γ x A)) (hγ : |γ| < 1)
    (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A) (ha : 0 < a)
    (ht : Tendsto (fun i => ∫ q, heatProbe a q ∂νs i) atTop
      (𝓝 (A * ((1-γ^2) ^ (-x) * a ^ (-2*x))))) : SoftThreshold νs γ := by
  rw [← continuum_heat hγ hx hA ha] at ht
  exact fun M _ _ hε => h.full_threshold (continuum_inside _ _ _) ha
    (continuum_heat_integrable hγ hx hx' A ha) ht M hε

end Quench
end
