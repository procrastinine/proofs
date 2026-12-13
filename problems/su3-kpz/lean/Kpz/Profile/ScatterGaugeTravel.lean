import Kpz.Profile.ScatterGaugeObservation
import Kpz.Profile.ScatterGaugeDecay

/-!
# From a travelling correlation to the two densities

The numbers of spins and the probability spaces can vary with the
approximation scale. Independence is only required within a slice.
The two slices may be coupled by an arbitrary measure-preserving
reordering, provided their averaged suffixes have bounded relative
variance.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Profile.Gauge

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] [Nontrivial E] [FiniteDimensional ℝ E]

def FromSlices (T : E →L[ℝ] ℝ) (R K : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (Ω ι κ : Type) (_ : TopologicalSpace Ω) (_ : MeasurableSpace Ω)
    (_ : CompactSpace Ω) (_ : OpensMeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (_ : Fintype ι) (_ : Fintype κ) (_ : Nonempty ι) (_ : Nonempty κ)
    (A : Slice μ E ι R K) (B : Slice μ E κ R K) (u u' : ι → ℝ) (v v' : κ → ℝ),
      Relative A B ∧ (∀ i, |u i| ≤ K) ∧ (∀ i, |u' i| ≤ K) ∧
      (∀ i, |v i| ≤ K) ∧ (∀ i, |v' i| ≤ K) ∧
      f = fun s => mixed μ T (observe A u) (observe B v) s +
        mixed μ T (observe A u') (observe B v') s

theorem FromSlices.controls {T : E →L[ℝ] ℝ} {R K : ℝ} {f : ℝ → ℝ}
    (h : FromSlices T R K f) (ht : Cyclic T) (hr : 0 < R) (hk : 0 ≤ K) (m : ℕ) :
    Controlled R (2*budget T K m 1 1 K K) (Icc 0 1) m f := by
  obtain ⟨Ω,ι,κ,_,_,_,_,μ,_,_,_,_,_,A,B,u,u',v,v',h,hu,hu',hv,hv',rfl⟩ := h
  rw [two_mul]
  exact (h.linear hr hk ht hu hv m).add (h.linear hr hk ht hu' hv' m)

theorem moving_of_slices {G : ℝ → ℝ} {T : E →L[ℝ] ℝ} {K : ℝ}
    (ht : Cyclic T) (hk : 0 ≤ K)
    {ν : ProbabilityMeasure ℝ} (hν : Integrable (fun z => z^2) (ν : Measure ℝ))
    (h : ∀ P R : ℝ, 1 ≤ P → 1 ≤ R → R ≤ P → ∃ b : ℕ → ℝ → ℝ,
      (∀ᶠ j in atTop, FromSlices T R K (b j)) ∧
      ∀ s ∈ Icc (0:ℝ) 1, Tendsto (fun j => b j s) atTop
        (𝓝 (packet ν (response G) P (R^2) s))) : Moving G := by
  refine ⟨ν,hν,fun m => ⟨2*budget T K m 1 1 K K,
    mul_nonneg (by norm_num) (budget_nonneg _ hk _ _ _ _ _),?_⟩⟩
  intro P R hp hr hrp
  obtain ⟨b,hb,hc⟩ := h P R hp hr hrp
  exact ⟨b,hb.mono (fun j hj => hj.controls ht (zero_lt_one.trans_le hr) hk m),hc⟩

end Kpz.Profile.Gauge
