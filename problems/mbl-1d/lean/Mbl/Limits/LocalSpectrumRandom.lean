module

public import Mbl.Limits.LocalSpectrumGrid

/-!
# Uniform local spectral bounds with a random prefactor

The hypotheses separate three inputs. A successful pair of cuts
supplies thermal observables, one conditional estimate controls the
search, and a small-value bound controls the overlap. The conclusion
holds simultaneously in a countable family of volumes and in the
limit of their autocorrelations.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Slow

open CutScale Mbl.Transport

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g η C c A ν : ℝ} {f : Ω → ℝ} {s : Bool → ℝ → ℕ → ℕ → Set Ω}

lemma floor_positive (hν : 0 < ν)
    (hf : ∀ u : ℝ, 0 < u → u ≤ 1 → P.real {ω | f ω ≤ u} ≤ A * u^ν) :
    ∀ᵐ ω ∂P, 0 < f ω := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  have ht : Tendsto (fun u : ℝ => A * u^ν) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const hν.le).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)
    simpa only [ContinuousWithinAt,Real.zero_rpow hν.ne',mul_zero] using
      (show Tendsto (fun u : ℝ => u^ν) (𝓝[>] 0) (𝓝 ((0 : ℝ)^ν)) from h).const_mul A
  refine le_antisymm (ge_of_tendsto ht ?_) measureReal_nonneg
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  refine le_trans (measureReal_mono ?_) (hf u hu.1 hu.2.le)
  intro ω hω
  exact (le_of_not_gt hω).trans hu.1.le

/-- A pair of successful test intervals of length 2n, one in each
direction, at every scale. Distances here are measured from the start
of the search at radius R. -/
def Paired (s : Bool → ℝ → ℕ → ℕ → Set Ω) (g η M : ℝ) (ω : Ω) : Prop :=
  1 ≤ M ∧ ∀ b n, 3 ≤ n →
    ∃ j : ℕ, ω ∈ s b M n j ∧ (j+1 : ℝ) * (2*n) ≤ radius g η M n

variable {H : ℕ → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {F : Ω → ∀ i, Dynamics (H i)} {x : Ω → ∀ i, H i}
    {σ : Ω → ℕ → Measure ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {G : Ω → Dynamics V} {z : Ω → V} {μ : Ω → Measure ℝ} [∀ ω, IsFiniteMeasure (μ ω)]

/-- From conditional success probabilities, overlap anti-concentration
and the two-cut estimates, derive a common measurable coefficient
with a negative moment. In the limiting state the real autocorrelation
has infinite absolute integral and divergent Laplace transform. -/
theorem local_spectrum (hg : 0 < g) (hη : 0 < η) (hη₁ : η < 1)
    (hC : 0 < C) (hc : 0 < c) (hA : 0 < A) (hν : 0 < ν)
    (hs : ∀ b M n j, MeasurableSet (s b M n j))
    (hfail : ∀ b M, 1 ≤ M → ∀ n, 3 ≤ n → ∀ j,
      P.real (miss (s b M) n (j+1)) ≤
        (1 - Real.exp (-(η*g)*n)) * P.real (miss (s b M) n j))
    (hmf : Measurable f)
    (hf : ∀ u : ℝ, 0 < u → u ≤ 1 → P.real {ω | f ω ≤ u} ≤ A * u^ν)
    (hcut : ∀ᵐ ω ∂P, 0 < f ω → ∀ M : ℝ, Paired s g η M ω →
      ∀ i, (F ω i).CutTrials (x ω i) g η C c (f ω) M)
    (hσ : ∀ᵐ ω ∂P, ∀ i t, ⟪x ω i,(F ω i).U t (x ω i)⟫_ℂ = charFun (σ ω i) t)
    (hμ : ∀ᵐ ω ∂P, ∀ t, ⟪z ω,(G ω).U t (z ω)⟫_ℂ = charFun (μ ω) t)
    (hl : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun i => ⟪x ω i,(F ω i).U t (x ω i)⟫_ℂ)
      atTop (𝓝 ⟪z ω,(G ω).U t (z ω)⟫_ℂ)) :
    ∃ B : Ω → ℝ, Measurable B ∧ (∃ q : ℝ, 0 < q ∧ Integrable (fun ω => B ω^(-q)) P) ∧
      ∀ᵐ ω ∂P, 0 < B ω ∧
        (∀ i, (F ω i).SlowWindows (x ω i) η (B ω) (σ ω i)) ∧
        (G ω).SlowWindows (z ω) η (B ω) (μ ω) ∧
        (¬ IntegrableOn ((G ω).autocorrelation (z ω)) (Set.Ioi 0)) ∧
        Tendsto (regularized (G ω) (z ω)) (𝓝[>] 0) atTop := by
  obtain ⟨M,hmM,⟨K,b,hK,hb,hM⟩,hw⟩ := two_sided_grid hg hη hs hfail
  obtain ⟨κ,hκ,hh⟩ := Dynamics.CutTrials.local_spectrum hg hη.le hC hc
  have hpf := floor_positive hν hf
  have hpM : ∀ᵐ ω ∂P, 0 < M ω := hw.mono (fun _ h => zero_lt_one.trans_le h.1)
  have hp : 0 < 3 + η := by positivity
  have hpow : Measurable (fun ω => f ω^(3+η)) :=
    (Real.continuous_rpow_const hp.le).measurable.comp hmf
  refine ⟨fun ω => κ * (f ω)^(3+η) / M ω,(hpow.const_mul κ).div hmM,
    negative_moment hκ hp hν hb hA hK hmf hmM hpf hpM hf hM,?_⟩
  filter_upwards [hw,hpf,hcut,hσ,hμ,hl] with ω hω hfω hcω hσ' hμ' hl'
  obtain ⟨hi,hh'⟩ := hh (hcω hfω _ hω) hσ'
  have h := hh' hμ' hl'
  exact ⟨h.time.pos,hi,h,h.time.not_integrable hη.le hη₁,
    h.regularized_diverges hμ' hη.le hη₁⟩

end Slow

end Mbl.Limits
