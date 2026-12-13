import Kpz.Profile.ScatterGaugeWords

/-!
# Bounded spatial tests

For a complex modulation the real part of the correlation is the
sum of its cosine and sine correlations. Both tests have the same
bound, independent of how quickly the coefficients oscillate.
-/

noncomputable section
open MeasureTheory Set
namespace Kpz.Profile.Gauge

variable {E ι κ Ω : Type} [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι] [Fintype κ]

def linearTest (u : ι → ℝ) : Words Unit ι E E :=
  fun f => u (f ()) • ContinuousMultilinearMap.ofSubsingleton ℝ E E () (.id ℝ E)

omit [Fintype ι] in
lemma linearTest_norm {u : ι → ℝ} {C : ℝ} (hu : ∀ i, |u i| ≤ C) (f : Unit → ι) :
    ‖linearTest (E := E) u f‖ ≤ C := by
  rw [linearTest,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (ContinuousMultilinearMap.norm_ofSubsingleton_id_le _ _ _)).trans (hu _)

omit [Fintype ι] in
lemma linearTest_covariant (u : ι → ℝ) (f : Unit → ι) :
    Covariant (linearTest (E := E) u f) := by
  apply Covariant.smul
  intro x z
  rw [ContinuousMultilinearMap.linearDeriv_apply,Fintype.sum_unique]
  change Function.update x () (turn (x ()) z) () = turn (x ()) z
  rw [Function.update_self]

lemma linearTest_sum (u : ι → ℝ) (x : ι → E) :
    expansion (linearTest u) x = ∑ i, u i • x i :=
  (Equiv.funUnique Unit ι).sum_comp (fun i => u i • x i)

variable [TopologicalSpace Ω] [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {R K : ℝ} {A : Slice μ E ι R K} {B : Slice μ E κ R K}

def observe (A : Slice μ E ι R K) (u : ι → ℝ) (s : ℝ) (z : Ω) :=
  ∑ i, u i • A.X s z i

lemma observe_eq (A : Slice μ E ι R K) (u : ι → ℝ) :
    observe A u = A.field (linearTest u) := by
  funext s z
  exact (linearTest_sum _ _).symm

variable [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsProbabilityMeasure μ]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [Nontrivial E]
  [FiniteDimensional ℝ E] [Nonempty ι] [Nonempty κ]
  {T : E →L[ℝ] ℝ} {u : ι → ℝ} {v : κ → ℝ}

theorem Relative.linear (h : Relative A B) (hr : 0 < R) (hk : 0 ≤ K) (ht : Cyclic T)
    (hu : ∀ i, |u i| ≤ K) (hv : ∀ i, |v i| ≤ K) (m : ℕ) :
    Controlled R (budget T K m 1 1 K K) (Icc 0 1) m (mixed μ T (observe A u) (observe B v)) := by
  rw [observe_eq,observe_eq]
  simpa only [Fintype.card_unit] using h.controls hr hk ht hk hk (linearTest_norm hu)
    (linearTest_norm hv) (linearTest_covariant u) (linearTest_covariant v) m

end Kpz.Profile.Gauge
