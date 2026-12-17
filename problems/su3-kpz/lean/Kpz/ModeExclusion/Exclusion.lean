import Kpz.ModeExclusion.TimeShift
import Kpz.ModeExclusion.Static

/-!
# Exclusion of independent stationary KPZ slopes

We use only the changes of charge of a single block length. The bulk
physical inputs are a Gaussian white-noise block field, a dilating
spin profile and the two scalar covariance formulas. Free scalar
transport is tested only at integer multiples of a common integer
scale. The KPZ input is the stationary variational transition with
the moment bounds in `VariationalMode`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


def spin (μ : Measure Ω) (Z : Process Ω) : Kernel :=
  fun t x => ∫ ω, Z t x ω * Z 0 0 ω ∂μ

namespace StationaryBlock

variable {Z : Process Ω} (h : StationaryBlock μ Z r)
    {f D : ℝ → ℝ}
    {Ξ : Type*} [MeasurableSpace Ξ] {κ : Measure Ξ} [SFinite κ]
    {J : ℕ → MarkSpace κ →ₗᵢ[ℝ] Lp ℝ 2 μ}
    {S : Submodule ℝ (Lp ℝ 2 κ)} {C : S → ℝ} {w : Ξ → ℝ}

include h

lemma correlation_eq {t : ℝ} (ht : 0 ≤ t) :
    correlation h.evolution h.static.triple.Z h.static.triple.Z t = spin μ Z t := by
  ext x : 1
  exact h.product le_rfl ht (h.first x) (h.first 0)

theorem harmonic (hr : 0 < r) (hs : SpinScale (spin μ Z) f D)
    (hc : LocalCovariance h.static.triple.Q r J S C)
    (hw : Measurable w) (hd : κ.map w ≪ volume) (hf : FreeTransport h.evolution J w S) :
    ∃ R : Set ℝ, volume R ≠ 0 ∧ HarmonicSignal flat (statistic μ (change Z)) R := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  apply h.block_field.harmonic (f:=f) (D:=D) hr' _
    (hc.limit h.static.triple.second hr') hw hd hf
  refine ⟨hs.weight,hs.finite,hs.mass,hs.grows,hs.sublinear,fun t ht x => ?_⟩
  rw [h.correlation_eq ht.le,h.correlation_eq le_rfl]
  exact hs.covariance t ht x

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {ι : Type*} {Y : ι → Process Ω'} {α drift : ι → ℝ}

/-- The law of the block change cannot agree at every positive time
and position with that of a square-summable family of independent
stationary modes and an independent Gaussian. The mode speeds may
be dense. -/
theorem excludes_variational [Countable ι] (hr : 0 < r) (hs : SpinScale (spin μ Z) f D)
    (hc : LocalCovariance h.static.triple.Q r J S C)
    (hw : Measurable w) (hd : κ.map w ≪ volume) (hf : FreeTransport h.evolution J w S)
    (hα : Summable fun i => α i ^ 2)
    (hy : ∀ i, VariationalMode ν (Y i) (drift i) r) :
    ¬ IndependentSum ν Y α μ (change Z) := by
  obtain ⟨R,hR,he⟩ := h.harmonic hr hs hc hw hd hf
  exact he.excludes_variational hR hr hα hy

/-- The finite statement needs no convergence assumption or auxiliary
Gaussian variable. Independence is needed only for the block changes
at the point being tested. -/
theorem excludes_finite [Fintype ι] (hr : 0 < r) (hs : SpinScale (spin μ Z) f D)
    (hc : LocalCovariance h.static.triple.Q r J S C)
    (hw : Measurable w) (hd : κ.map w ≪ volume) (hf : FreeTransport h.evolution J w S)
    (hy : ∀ i, VariationalMode ν (Y i) (drift i) r)
    (hi : ∀ t x : ℝ, 0 < t → iIndepFun (fun i => change (Y i) t x) ν) (α : ι → ℝ) :
    ¬ ∀ t x : ℝ, 0 < t → IdentDistrib (modeSum α Y t x univ) (change Z t x) ν μ := by
  obtain ⟨R,hR,he⟩ := h.harmonic hr hs hc hw hd hf
  exact he.excludes_finite hR hr hy hi α

end StationaryBlock
end Kpz.ModeExclusion
