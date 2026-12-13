module

public import Mbl.Counting.BlockCharge
public import Mbl.Counting.BlockIndependent
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Connected memory of trigonometric functions of a block charge

For a pair of measurements each marginal has the product distribution
on the block. The joint law can be arbitrary. In particular the second
measurement need not be independent of the first. We subtract the
product of the two means before selecting any test angle.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting

open Finset MeasureTheory
open scoped BigOperators

namespace Block

variable {S Ω : Type*} [Fintype S] [MeasurableSpace Ω] {s : Site S} {n : ℕ}
    {P : Measure Ω} {Y Z : Ω → ℝ}

/-- Connected correlation of the initial and final measurements.
For the triangular observation window this is the averaged squared
norm of the time average of the centered observable. -/
def connected (P : Measure Ω) (Y Z : Ω → ℝ) (f : ℝ → ℝ) :=
  (∫ ω, f (Y ω) * f (Z ω) ∂P) - (∫ ω, f (Y ω) ∂P) * ∫ ω, f (Z ω) ∂P

/-- Each measurement separately has the tracial block distribution. -/
structure Marginal (s : Site S) (n : ℕ) (P : Measure Ω) (Y : Ω → ℝ) : Prop where
  measurable : Measurable Y
  product : ∀ f : ℝ → ℝ, (∫ ω, f (Y ω) ∂P) = s.mean n f

/-- The two observables tested at each frequency. -/
def trig (M : (ℝ → ℝ) → ℝ) (θ : ℝ) :=
  M (fun x => Real.cos (θ*x)) + M (fun x => Real.sin (θ*x))

variable [IsProbabilityMeasure P] {R a : ℝ} {q : ℕ}

private theorem int_cos (hY : Measurable Y) (θ : ℝ) :
    Integrable (fun ω => Real.cos (θ * Y ω)) P := by
  refine Integrable.of_bound (hY.const_mul θ).cos.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _

private theorem int_sin (hY : Measurable Y) (θ : ℝ) :
    Integrable (fun ω => Real.sin (θ * Y ω)) P := by
  refine Integrable.of_bound (hY.const_mul θ).sin.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _

/-- For product marginals the subtraction is the one computed from
the n independent sites. This identity is exact at every frequency. -/
theorem trig_eq (hY : Marginal s n P Y) (hZ : Marginal s n P Z) (θ : ℝ) :
    trig (connected P Y Z) θ =
      (∫ ω, Real.cos (θ*(Y ω-Z ω)) ∂P) -
      ((s.mean n (fun x => Real.cos (θ*x)))^2 + (s.mean n (fun x => Real.sin (θ*x)))^2) := by
  have hc : Integrable (fun ω => Real.cos (θ*Y ω) * Real.cos (θ*Z ω)) P :=
    (int_cos hY.measurable θ).mul_bdd (c := 1) (hZ.measurable.const_mul θ).cos.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hs : Integrable (fun ω => Real.sin (θ*Y ω) * Real.sin (θ*Z ω)) P :=
    (int_sin hY.measurable θ).mul_bdd (c := 1) (hZ.measurable.const_mul θ).sin.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  unfold trig connected
  rw [hY.product (fun x => Real.cos (θ*x)),hZ.product (fun x => Real.cos (θ*x)),
    hY.product (fun x => Real.sin (θ*x)),hZ.product (fun x => Real.sin (θ*x))]
  simp_rw [mul_sub,Real.cos_sub]
  rw [integral_add hc hs]
  ring

/-- On a set of sufficiently small differences the discrete angle
average has a positive lower bound. On its complement the average
remains nonnegative. -/
theorem large_kernel (hY : Measurable Y) (hZ : Measurable Z)
    (ha : 0 ≤ a) (hR : a*(2*R) ≤ 1/2)
    {B : Set Ω} (hB : MeasurableSet B) (hc : ∀ ω ∈ B, |Y ω-Z ω| ≤ 2*R) (q : ℕ) :
    (3/4 : ℝ)*q^2 * P.real B ≤
      ∑ i ∈ range q, ∑ j ∈ range q, ∫ ω, Real.cos (angle a q i j * (Y ω-Z ω)) ∂P := by
  have hi (i j : ℕ) (_ : j ∈ range q) :
      Integrable (fun ω => Real.cos (angle a q i j * (Y ω-Z ω))) P :=
    int_cos (hY.sub hZ) _
  have hj (i : ℕ) (_ : i ∈ range q) :
      Integrable (fun ω => ∑ j ∈ range q, Real.cos (angle a q i j * (Y ω-Z ω))) P :=
    integrable_finsetSum _ (hi i)
  have ht : ∫ ω, ((3/4 : ℝ)*q^2) * B.indicator (1 : Ω → ℝ) ω ∂P ≤
      ∫ ω, kernel a q (Y ω-Z ω) ∂P := by
    refine integral_mono (((integrable_const _).indicator hB).const_mul _)
      (integrable_finsetSum _ hj) ?_
    intro ω
    change _ * B.indicator (1 : Ω → ℝ) ω ≤ kernel _ _ _
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω,Pi.one_apply,mul_one]
      exact kernel_close ha hR (hc ω hω) q
    rw [Set.indicator_of_notMem hω,mul_zero]
    exact kernel_nonneg _ _ _
  unfold kernel at ht
  rw [integral_const_mul,integral_indicator_one hB,integral_finsetSum _ hj] at ht
  simp_rw [integral_finsetSum _ (hi _)] at ht
  exact ht

/-- Connected correlations, summed over the grid, retain the
contribution of the close pairs up to an explicit product-law cost. -/
theorem grid_memory (hY : Marginal s n P Y) (hZ : Marginal s n P Z)
    (ha : 0 ≤ a) (ha' : a ≤ s.radius) (hR : a*(2*R) ≤ 1/2)
    (hq : 0 < q) (hn : 4*(q : ℝ)^2 ≤ n*a^2)
    {B : Set Ω} (hB : MeasurableSet B) (hc : ∀ ω ∈ B, |Y ω-Z ω| ≤ 2*R) :
    (3/4 : ℝ)*q^2 * P.real B - 2*q ≤
      ∑ i ∈ range q, ∑ j ∈ range q, trig (connected P Y Z) (angle a q i j) := by
  simp_rw [trig_eq hY hZ,sum_sub_distrib]
  exact sub_le_sub (large_kernel hY.measurable hZ.measurable ha hR hB hc q)
    (independent hq hn ha fun _ hθ => s.mean_bound _ (hθ.trans ha'))

end Block

end Mbl.Counting
