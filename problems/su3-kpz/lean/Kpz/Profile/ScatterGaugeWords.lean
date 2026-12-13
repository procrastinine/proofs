import Kpz.Profile.ScatterGaugeControl
import Kpz.Profile.ScatterGaugeConnection
import Kpz.Profile.ScatterGaugeSlice

/-!
# Repeated differences of the two-slice trace

The order controls the word lengths and the number of insertions.
At fixed order all constants depend only on the finite-dimensional
spin space, the test, and the variance bounds.
-/

noncomputable section
open MeasureTheory Set
namespace Kpz.Profile.Gauge

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]

def insertionCost (T : E →L[ℝ] ℝ) (K : ℝ) (n m : ℕ) (B D : ℝ) :=
  ‖T‖ * (2 + 2*(momentCost E n K * B^4) + 2*(momentCost E m K * D^4) +
    momentCost E n K * ((n:ℝ)*B)^4 + momentCost E m K * ((m:ℝ)*D)^4 + K)

def budget (T : E →L[ℝ] ℝ) (K : ℝ) : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, n, m, B, D => ‖T‖ * (1 + momentCost E n K * B^4 + momentCost E m K * D^4)
  | i+1, n, m, B, D => budget T K i (n+1) m (n*(2*B)) D +
      budget T K i n (m+1) B (m*(2*D)) + insertionCost T K n m B D

lemma insertionCost_nonneg (T : E →L[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K) (n m : ℕ) (B D : ℝ) :
    0 ≤ insertionCost T K n m B D := by
  have := momentCost_nonneg E n hK
  have hm := momentCost_nonneg E m hK
  unfold insertionCost
  positivity

lemma budget_nonneg (T : E →L[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K) (i n m : ℕ) (B D : ℝ) :
    0 ≤ budget T K i n m B D := by
  induction i generalizing n m B D with
  | zero =>
    have := momentCost_nonneg E n hK
    have hm := momentCost_nonneg E m hK
    rw [budget]
    positivity
  | succ i ih =>
    rw [budget]
    exact add_nonneg (add_nonneg (ih _ _ _ _) (ih _ _ _ _)) (insertionCost_nonneg _ hK _ _ _ _)

variable {Ω ι κ : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [Nontrivial E]
  [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] {R K : ℝ}
  {T : E →L[ℝ] ℝ} {A : Slice μ E ι R K} {B : Slice μ E κ R K}

def relative (A : Slice μ E ι R K) (B : Slice μ E κ R K) (s : ℝ) (z : Ω) :=
  R • (B.M s z - A.M s z)

def Relative (A : Slice μ E ι R K) (B : Slice μ E κ R K) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, (∫ z, ‖relative A B s z‖^2 ∂μ) ≤ K

omit [IsProbabilityMeasure μ] [Nonempty ι] [Nonempty κ] [BorelSpace E] [Nontrivial E]
  [FiniteDimensional ℝ E] [SecondCountableTopology E] [CompleteSpace E] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] in
lemma relative_cont (A : Slice μ E ι R K) (B : Slice μ E κ R K) :
    Continuous (Function.uncurry (relative A B)) :=
  continuous_const.smul (B.rotation.sub A.rotation)

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {U : Words α ι E E} {V : Words β κ E E} {C D : ℝ}

lemma averaged_error (T : E →L[ℝ] ℝ) (h : Relative A B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hu : ∀ f, ‖U f‖ ≤ C) (hv : ∀ f, ‖V f‖ ≤ D)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    |∫ z, remainder T (A.field U s z) (B.field V s z) (A.error U s z)
      (B.error V s z) (relative A B s z) ∂μ| ≤
        insertionCost T K (Fintype.card α) (Fintype.card β) C D := by
  refine (average_remainder T (at_time (A.field_cont U) s) (at_time (B.field_cont V) s)
    (at_time (A.error_cont U) s) (at_time (B.error_cont V) s)
      (at_time (relative_cont A B) s)).trans ?_
  unfold insertionCost
  gcongr
  · exact A.field_moment hc hu hs
  · exact B.field_moment hd hv hs
  · exact A.error_moment hc hu hs
  · exact B.error_moment hd hv hs
  · exact h s hs

theorem Relative.controls (h : Relative A B) (hr : 0 < R) (hk : 0 ≤ K) (ht : Cyclic T)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hu : ∀ f, ‖U f‖ ≤ C) (hv : ∀ f, ‖V f‖ ≤ D)
    (hx : ∀ f, Covariant (U f)) (hy : ∀ f, Covariant (V f)) (i : ℕ) :
    Controlled R (budget T K i (Fintype.card α) (Fintype.card β) C D)
      (Icc 0 1) i (mixed μ T (A.field U) (B.field V)) := by
  induction i generalizing α β C D with
  | zero =>
    intro s hs
    rw [budget]
    apply (average_pair T (at_time (A.field_cont U) s) (at_time (B.field_cont V) s)).trans
    gcongr
    · exact A.field_moment hc hu hs
    · exact B.field_moment hd hv hs
  | succ i ih =>
    let e := fun s => R⁻¹ * ∫ z, remainder T (A.field U s z) (B.field V s z) (A.error U s z)
       (B.error V s z) (relative A B s z) ∂μ
    have ha := ih (by positivity : 0 ≤ (Fintype.card α:ℝ)*(2*C)) hd
      (raised_norm hu A.coeff) hv (raised_covariant hx A.c) hy
    have hb := ih hc (by positivity : 0 ≤ (Fintype.card β:ℝ)*(2*D)) hu
      (raised_norm hv B.coeff) hx (raised_covariant hy B.c)
    rw [Fintype.card_option] at ha hb
    rw [budget]
    refine ⟨_,e,(ha.add hb).mono hr.le (le_add_of_nonneg_right (insertionCost_nonneg T hk _ _ _ _)),?_,?_⟩
    · intro s hs
      unfold e
      rw [abs_mul,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((averaged_error T h hc hd hu hv hs).trans
        (le_add_of_nonneg_left (add_nonneg (budget_nonneg _ hk _ _ _ _ _)
          (budget_nonneg _ hk _ _ _ _ _)))) (by positivity)
    · intro s _
      apply mixed_deriv (M := A.M) ht (A.field_cont _) (B.field_cont _)
        (A.field_cont _) (B.field_cont _) (A.error_cont _) (B.error_cont _)
        (relative_cont A B) (A.field_deriv hr hx) _ s
      intro t z
      rw [relative,inv_smul_smul₀ hr.ne',show A.M t z + (B.M t z-A.M t z) = B.M t z by abel]
      exact B.field_deriv hr hy t z

end Kpz.Profile.Gauge
