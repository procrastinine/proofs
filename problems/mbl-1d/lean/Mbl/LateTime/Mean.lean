module

public import Mbl.Memory.Plateau
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Continuous-time averages of finite observables

The average uses the real interval from zero to T. It commutes with
every continuous real-linear map, including adjoints and changes of
basis. In finite dimension, entrywise convergence suffices for
convergence as an operator.
-/

@[expose] public section
noncomputable section

open Matrix Filter Finset
open scoped Topology Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Cesàro average in the ambient real normed space. -/
def mean (f : ℝ → V) (T : ℝ) := T⁻¹ • ∫ t in (0:ℝ)..T, f t

/-- Continuity of the integrand and convergence of its averages. -/
structure HasMean (f : ℝ → V) (x : V) : Prop where
  continuous : Continuous f
  tendsto : Tendsto (mean f) atTop (𝓝 x)

variable {f g : ℝ → V} {x y : V}

namespace HasMean

theorem const (x : V) [CompleteSpace V] : HasMean (fun _ => x) x := by
  refine ⟨continuous_const, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  simp [mean, smul_smul, hT.ne']

theorem sub (h : HasMean f x) (k : HasMean g y) : HasMean (fun t => f t - g t) (x - y) := by
  refine ⟨h.continuous.sub k.continuous, (h.tendsto.sub k.tendsto).congr ?_⟩
  intro T
  unfold mean
  rw [intervalIntegral.integral_sub (h.continuous.intervalIntegrable _ _)
    (k.continuous.intervalIntegrable _ _), smul_sub]

theorem add (h : HasMean f x) (k : HasMean g y) : HasMean (fun t => f t + g t) (x + y) := by
  refine ⟨h.continuous.add k.continuous, (h.tendsto.add k.tendsto).congr ?_⟩
  intro T
  unfold mean
  rw [intervalIntegral.integral_add (h.continuous.intervalIntegrable _ _)
    (k.continuous.intervalIntegrable _ _), smul_add]

theorem sum {α : Type*} (s : Finset α) {F : α → ℝ → V} {X : α → V}
    (h : ∀ i ∈ s, HasMean (F i) (X i)) :
    HasMean (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, X i) := by
  refine ⟨continuous_finsetSum _ fun i hi => (h i hi).continuous, ?_⟩
  refine (tendsto_finsetSum s (fun i hi => (h i hi).tendsto)).congr ?_
  intro T
  rw [mean, intervalIntegral.integral_finsetSum
    (fun i hi => (h i hi).continuous.intervalIntegrable _ _), smul_sum]
  rfl

variable [CompleteSpace V] [CompleteSpace W]

theorem map (h : HasMean f x) (L : V →L[ℝ] W) : HasMean (fun t => L (f t)) (L x) := by
  refine ⟨L.continuous.comp h.continuous, (L.continuous.continuousAt.tendsto.comp h.tendsto).congr ?_⟩
  intro T
  rw [Function.comp_apply, mean, mean, L.intervalIntegral_comp_comm
    (h.continuous.intervalIntegrable _ _), map_smul]

section Algebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {F : ℝ → R} {X : R}

theorem const_mul (h : HasMean F X) (Y : R) : HasMean (fun t => Y * F t) (Y * X) :=
  h.map (ContinuousLinearMap.mul ℝ R Y)

theorem mul_const (h : HasMean F X) (Y : R) : HasMean (fun t => F t * Y) (X * Y) :=
  h.map ((ContinuousLinearMap.mul ℝ R).flip Y)

theorem adjoint [StarRing R] [StarModule ℝ R] [ContinuousStar R] (h : HasMean F X) :
    HasMean (fun t => star (F t)) (star X) :=
  h.map (starL' ℝ).toContinuousLinearMap

end Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ℝ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ}

theorem basis (h : HasMean F X) (U : Matrix ι ι ℂ) :
    HasMean (fun t => coords U (F t)) (coords U X) :=
  (h.const_mul (star U)).mul_const U

theorem of_basis {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ))
    (h : HasMean (fun t => coords U (F t)) X) :
    HasMean F (coords (star U) X) := by
  simpa only [coords_inv hU] using h.basis (star U)

theorem of_entries (h : ∀ i j, HasMean (fun t => F t i j) (X i j)) : HasMean F X := by
  have hc := continuous_matrix (f := F) fun i j => (h i j).continuous
  refine ⟨hc, ?_⟩
  change Tendsto (fun T i j => mean F T i j) atTop (𝓝 (fun i j => X i j))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  refine (h i j).tendsto.congr fun T => ?_
  change mean (fun t => L (F t)) T = L (mean F T)
  rw [mean, mean, L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _), map_smul]

end HasMean

end Mbl.LateTime
