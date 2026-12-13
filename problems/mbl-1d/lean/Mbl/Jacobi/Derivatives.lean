module

public import Mbl.Jacobi.Branches
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Derivatives of labelled eigenvalues and their local masses

The eigenvalue derivative equals the local mass. Differentiating that
mass at another site gives the reduced-resolvent formula. These are
ordinary derivatives of the actual ordered spectral data, proved from
the local expansion without any smoothness hypothesis.
-/

@[expose] public section
noncomputable section

open Matrix Finset Function Filter
open scoped Topology

namespace Mbl.Jacobi

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (x : I → ℝ)

namespace Branch

variable (i a : I)

private lemma step {g : ℝ → ℝ} {s : ℝ} (c : ℝ) (hg : ContinuousAt g s) :
    HasDerivAt (fun t => c + (t - s) * g t) (g s) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply (hg.continuousWithinAt (s := {s}ᶜ)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ s at ht
  rw [slope_def_field]
  field_simp
  ring

/-- Differentiability of the level in the resampled coordinate. -/
theorem energy_derivative (hs : Injective (levels hA x)) :
    HasDerivAt (energy hA x i a) ((sampledBasis hA x).entry a i ^ 2) (x i) := by
  have h := step (levels hA x a)
    ((amplitude_continuous hA x i a hs).fun_mul
      (continuousAt_const (y := (sampledBasis hA x).entry a i)))
  rw [amplitude_self, ← sq] at h
  exact h.congr_of_eventuallyEq ((eventually_regular hA x i a hs).mono fun _ ht => ht.energy_eq)

/-- The variation from the resolvent equals the one found by solving
the linearized eigenvector equation. -/
lemma tangent_eq (j : I) :
    Frame.tangent (levels hA x) (sampledBasis hA x).entry (Frame.localField i) a j =
      (sampledBasis hA x).entry a i * green hA x i a j (x i) := by
  simp only [Frame.tangent, Frame.coefficient, Frame.localField_dot, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, green, energy_self]
  rw [← add_sum_erase _ _ (mem_univ a)]
  simp only [sub_self, div_zero, zero_mul, zero_add, mul_sum]
  exact sum_congr rfl fun b _ => by ring

lemma chart_derivative (hs : Injective (levels hA x)) (j : I) :
    HasDerivAt (chart hA x i a j)
      (Frame.tangent (levels hA x) (sampledBasis hA x).entry (Frame.localField i) a j)
      (x i) := by
  have h := step ((sampledBasis hA x).entry a j)
    ((amplitude_continuous hA x i a hs).fun_mul (green_continuous hA x i a hs j))
  rw [amplitude_self, ← tangent_eq] at h
  exact h

lemma square_derivative (hs : Injective (levels hA x)) (j : I) :
    HasDerivAt (fun t => chart hA x i a j t ^ 2)
      (2 * (sampledBasis hA x).entry a j *
        Frame.tangent (levels hA x) (sampledBasis hA x).entry (Frame.localField i) a j)
      (x i) := by
  simpa using (chart_derivative hA x i a hs j).fun_pow 2

lemma norm_derivative (hs : Injective (levels hA x)) :
    HasDerivAt (squareNorm hA x i a) 0 (x i) := by
  let U := sampledBasis hA x
  let w := Frame.tangent (levels hA x) U.entry (Frame.localField i)
  have hd : U.entry a ⬝ᵥ w a = 0 := by
    unfold w
    rw [Frame.dot_tangent _ _ _ U.orthogonal, Frame.coefficient]
    simp
  have hz : ∑ j, 2 * U.entry a j * w a j = 0 := by
    simp only [mul_assoc, ← mul_sum]
    exact mul_eq_zero_of_right 2 hd
  rw [← hz]
  exact HasDerivAt.fun_sum (fun j _ => square_derivative hA x i a hs j)

/-- A local mass has a derivative independent of any choice of signs
for the eigenvectors at the nearby matrices. -/
theorem mass_derivative (hs : Injective (levels hA x)) (j : I) :
    HasDerivAt (fun t => vector hA x i a t j ^ 2)
      (2 * (sampledBasis hA x).entry a j *
        Frame.tangent (levels hA x) (sampledBasis hA x).entry (Frame.localField i) a j)
      (x i) := by
  have hd := (square_derivative hA x i a hs j).fun_div (norm_derivative hA x i a hs) (by simp)
  rw [squareNorm_self, mul_one, mul_zero, sub_zero, one_pow, div_one] at hd
  exact hd.congr_of_eventuallyEq
    ((eventually_regular hA x i a hs).mono fun _ ht => ht.mass_eq j)

/-- A simple spectrum stays simple under a sufficiently small
one-coordinate change. -/
theorem eventually_simple (hs : Injective (levels hA x)) :
    ∀ᶠ t in 𝓝 (x i), Injective (levels hA (update x i t)) := by
  unfold Injective
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  by_cases h : a = b
  · exact Eventually.of_forall fun _ _ => h
  have hc := ((energy_continuous hA x i a).sub (energy_continuous hA x i b)).continuousAt
    (x := x i)
  have he : (energy hA x i a - energy hA x i b) (x i) ≠ 0 := by
    rw [Pi.sub_apply, energy_self, energy_self]
    exact sub_ne_zero.mpr (hs.ne h)
  exact (hc.eventually_ne he).mono fun t ht ht' => (ht (sub_eq_zero.mpr ht')).elim

end Branch

/-- An arbitrary weighted sum of ordered eigenvalues. -/
def energySum (d : I → ℝ) := ∑ a, d a * levels hA x a

/-- Derivative of a function of the disorder with only site i varying. -/
def fieldDerivative (f : (I → ℝ) → ℝ) (i : I) (x : I → ℝ) :=
  deriv (fun t => f (update x i t)) (x i)

variable (d : I → ℝ) (i j : I)

theorem hasDerivAt_energySum (hs : Injective (levels hA x)) :
    HasDerivAt (fun t => energySum hA (update x i t) d)
      (∑ a, d a * (sampledBasis hA x).entry a i ^ 2) (x i) :=
  HasDerivAt.fun_sum fun a _ => (Branch.energy_derivative hA x i a hs).const_mul (d a)

/-- Mixed second derivative of the energy sum, for any real symmetric
background and arbitrary coefficients. -/
theorem hasDerivAt_fieldDerivative (hs : Injective (levels hA x)) :
    HasDerivAt (fun t => fieldDerivative (fun y => energySum hA y d) j (update x i t))
      (∑ a, d a * (2 * (sampledBasis hA x).entry a j *
        Frame.tangent (levels hA x) (sampledBasis hA x).entry (Frame.localField i) a j))
      (x i) := by
  have h := HasDerivAt.fun_sum (u := univ)
    (fun a _ => (Branch.mass_derivative hA x i a hs j).const_mul (d a))
  exact h.congr_of_eventuallyEq ((Branch.eventually_simple hA x i hs).mono
    fun t ht => (hasDerivAt_energySum hA (update x i t) d j ht).deriv)

end Mbl.Jacobi
