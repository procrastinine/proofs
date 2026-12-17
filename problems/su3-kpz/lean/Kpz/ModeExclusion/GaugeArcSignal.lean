import Kpz.ModeExclusion.GaugeLocalDerivative
import Kpz.ModeExclusion.GaugeArcLength

/-!
# Linear observations along arcs of a common classical word
-/
noncomputable section
open MeasureTheory Set Filter
namespace Kpz.Profile.Gauge

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {Ω ι κ : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [Nontrivial E]
  [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] {R K : ℝ}
  {T : E →L[ℝ] ℝ} {A : Slice μ E ι R K} {B : Slice μ E κ R K}

theorem arc_signal [SecondCountableTopology Ω] (A : Slice μ E ι R K) (B : Slice μ E κ R K)
    (hr : 1 ≤ R) (hk : 0 ≤ K) (ht : Cyclic T)
    {u : ι → ℝ} {v : κ → ℝ} (hu : ∀ i, |u i| ≤ K) (hv : ∀ i, |v i| ≤ K)
    {h D : ℝ} (hh : h ∈ Icc (0:ℝ) 1)
    (hm : ∃ᶠ p : ℕ in atTop, ∑ k, (∫ z, ‖relative A B (node h p k) z‖^2 ∂μ) ≤
      D * R^2 * (p+1:ℝ)) :
    let f := mixed μ T (observe A u) (observe B v)
    |f h - f 0| ≤ (budget T K 1 1 1 K K + ‖T‖ * D) * R * h := by
  let r (s : ℝ) := ∫ z, ‖relative A B s z‖^2 ∂μ
  let c := budget T K 1 1 1 K K
  have hc : Continuous r := by
    have hx : Continuous (Function.uncurry fun s z => ‖relative A B s z‖^2) :=
      (relative_cont A B).norm.pow 2
    simpa only [Measure.restrict_univ,r] using
      continuous_parametric_integral_of_continuous (μ:=μ) hx isCompact_univ
  intro f
  apply arc_length (v:=fun s => R*c + (R⁻¹*‖T‖)*r s) hh
    (continuous_const.add (continuous_const.mul hc)).continuousOn
  · intro s hs
    unfold f
    rw [observe_eq,observe_eq]
    simpa only [Fintype.card_unit,c,r] using local_derivative (A:=A) (B:=B) hr hk ht hk hk
      (linearTest_norm hu) (linearTest_norm hv) (linearTest_covariant u)
      (linearTest_covariant v) ⟨hs.1,hs.2.trans hh.2⟩
  apply hm.mono
  intro p hp
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_succ,← Finset.mul_sum]
  have hR := zero_lt_one.trans_le hr
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp
    (show 0 ≤ R⁻¹*‖T‖ by positivity))).trans
  unfold c
  field_simp
  linarith

end Kpz.Profile.Gauge

