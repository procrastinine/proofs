import Kpz.Profile.ScatterGaugeObservation

/-!
# The local derivative with a measured relative rotation

A single differentiation keeps the relative rotation as an additive
cost at the time of evaluation. The word moments of each separate
slice are uniform.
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

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {U : Words α ι E E} {V : Words β κ E E} {C D s : ℝ}

private lemma mixed_bound (T : E →L[ℝ] ℝ) (A : Slice μ E ι R K) (B : Slice μ E κ R K)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hu : ∀ f, ‖U f‖ ≤ C) (hv : ∀ f, ‖V f‖ ≤ D)
    (hs : s ∈ Icc (0:ℝ) 1) :
    |mixed μ T (A.field U) (B.field V) s| ≤
      budget T K 0 (Fintype.card α) (Fintype.card β) C D := by
  rw [budget]
  apply (average_pair T (at_time (A.field_cont U) s) (at_time (B.field_cont V) s)).trans
  gcongr
  · exact A.field_moment hc hu hs
  · exact B.field_moment hd hv hs

theorem local_derivative (hr : 1 ≤ R) (hk : 0 ≤ K) (ht : Cyclic T)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hu : ∀ f, ‖U f‖ ≤ C) (hv : ∀ f, ‖V f‖ ≤ D)
    (hx : ∀ f, Covariant (U f)) (hy : ∀ f, Covariant (V f)) (hs : s ∈ Icc (0:ℝ) 1) :
    let f := mixed μ T (A.field U) (B.field V)
    DifferentiableAt ℝ f s ∧
    |deriv f s| ≤ R * budget T K 1 (Fintype.card α) (Fintype.card β) C D +
      (R⁻¹ * ‖T‖) * ∫ z, ‖relative A B s z‖^2 ∂μ := by
  let X := mixed μ T (A.field (raised U A.c)) (B.field V)
  let Y := mixed μ T (A.field U) (B.field (raised V B.c))
  let e := ∫ z, remainder T (A.field U s z) (B.field V s z) (A.error U s z)
    (B.error V s z) (relative A B s z) ∂μ
  let w := ∫ z, ‖relative A B s z‖^2 ∂μ
  have hp := zero_lt_one.trans_le hr
  have hh : HasDerivAt (mixed μ T (A.field U) (B.field V))
      (R * (X s + Y s) + R⁻¹ * e) s := by
    apply mixed_deriv (M := A.M) ht (A.field_cont _) (B.field_cont _)
      (A.field_cont _) (B.field_cont _) (A.error_cont _) (B.error_cont _)
      (relative_cont A B) (A.field_deriv hp hx) _ s
    intro t z
    rw [relative,inv_smul_smul₀ hp.ne',show A.M t z + (B.M t z-A.M t z) = B.M t z by abel]
    exact B.field_deriv hp hy t z
  have h₁ := mixed_bound T A B (by positivity : 0 ≤ (Fintype.card α:ℝ)*(2*C))
    hd (raised_norm hu A.coeff) hv hs
  have h₂ := mixed_bound T A B hc (by positivity : 0 ≤ (Fintype.card β:ℝ)*(2*D))
    hu (raised_norm hv B.coeff) hs
  rw [Fintype.card_option] at h₁ h₂
  let I := insertionCost T K (Fintype.card α) (Fintype.card β) C D
  have he : |e| ≤ I + ‖T‖ * w := by
    refine (average_remainder T (at_time (A.field_cont U) s) (at_time (B.field_cont V) s)
      (at_time (A.error_cont U) s) (at_time (B.error_cont V) s)
        (at_time (relative_cont A B) s)).trans ?_
    unfold I insertionCost
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply add_le_add_left _ _
    apply le_add_of_le_of_nonneg _ hk
    gcongr
    · exact A.field_moment hc hu hs
    · exact B.field_moment hd hv hs
    · exact A.error_moment hc hu hs
    · exact B.error_moment hd hv hs
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.deriv,budget]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (inv_pos.mpr hp)]
  apply (add_le_add (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) hp.le)
    (mul_le_mul_of_nonneg_left he (inv_pos.mpr hp).le)).trans
  rw [mul_add R⁻¹,← mul_assoc R⁻¹,mul_add R (_+_) _,add_assoc]
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hr).trans hr)
      (insertionCost_nonneg T hk _ _ _ _)) le_rfl)

end Kpz.Profile.Gauge

