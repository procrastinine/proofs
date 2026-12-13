module

public import Kpz.Profile.WaveSchurScalar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constructing the infinite Schur flow

In hyperbolic coordinates the system has bounded, uniformly Lipschitz
velocities, independent of the number of sites. Picard iteration therefore
converges on every finite time interval. This construction does not
require a prior choice of orthogonal polynomials.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Schur.Picard

theorem tangent (x : ℝ) : HasDerivAt tanh (1-tanh x^2) x := by
  rw [show tanh = sinh / cosh from funext (fun z => tanh_eq_sinh_div_cosh z)]
  refine ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne').congr_deriv ?_
  simp only [Pi.div_apply]
  have hx := cosh_pos x
  field_simp

theorem contract (x y : ℝ) : |tanh x - tanh y| ≤ |x-y| := by
  have hb : ∀ z ∈ univ, ‖deriv tanh z‖ ≤ 1 := by
    intro z _
    rw [(tangent z).deriv,norm_eq_abs,abs_of_pos (sub_pos.mpr (tanh_sq_lt_one _))]
    exact sub_le_self _ (sq_nonneg _)
  simpa only [norm_eq_abs,one_mul] using
    (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (tangent z).differentiableAt) hb (mem_univ y) (mem_univ x)

/-- Hyperbolic coordinates are indexed by the moving sites. -/
def coefficient (v : ℕ → ℝ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => tanh (v i x)

def rhs (v : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) :=
  coefficient v x i - coefficient v x (i+2)

lemma bound (v : ℕ → ℝ → ℝ) (x : ℝ) (i : ℕ) : |coefficient v x i| ≤ 1 := by
  cases i with
  | zero => simp [coefficient]
  | succ i => exact (abs_tanh_lt_one _).le

lemma speed (v : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) : ‖rhs v i x‖ ≤ 2 := by
  rw [rhs,norm_eq_abs]
  exact (abs_sub _ _).trans ((add_le_add (bound v x _) (bound v x _)).trans_eq (by norm_num))

lemma continuous_rhs {v : ℕ → ℝ → ℝ} (h : ∀ i, Continuous (v i)) (i : ℕ) :
    Continuous (rhs v i) := by
  have ht : Continuous tanh := continuous_iff_continuousAt.mpr fun x => (tangent x).continuousAt
  have hc (i : ℕ) : Continuous (fun x => coefficient v x i) := by
    cases i with
    | zero => exact continuous_const
    | succ i => exact ht.comp (h i)
  exact (hc i).sub (hc (i+2))

def iterate : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | k+1, i, x => ∫ t in (0:ℝ)..x, rhs (iterate k) i t

lemma primitive {v : ℕ → ℝ → ℝ} (h : ∀ i, Continuous (v i)) (i : ℕ) (x : ℝ) :
    HasDerivAt (fun s => ∫ t in (0:ℝ)..s, rhs v i t) (rhs v i x) x := by
  have hc := continuous_rhs h i
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma continuous_iterate (k i : ℕ) : Continuous (iterate k i) := by
  induction k generalizing i with
  | zero => exact continuous_const
  | succ k ih =>
    exact continuous_iff_continuousAt.mpr fun x => (primitive ih i x).continuousAt

lemma derivative (k i : ℕ) (x : ℝ) :
    HasDerivAt (iterate (k+1) i) (rhs (iterate k) i x) x :=
  primitive (continuous_iterate k) i x

lemma increment (k i : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ‖iterate (k+1) i x - iterate k i x‖ ≤ (2*x)^(k+1) / (k+1).factorial := by
  induction k generalizing i x with
  | zero =>
    rw [← mul_one (_ / _)]
    refine factorial_step (m:=0) (C:=2) (B:=1)
      (fun y _ => ((derivative 0 i y).sub (hasDerivAt_const y (0:ℝ))).hasDerivWithinAt)
      (by simp [iterate]) ?_ hx
    intro y _
    simpa using speed (iterate 0) i y
  | succ k ih =>
    rw [← mul_one (_ / _)]
    refine factorial_step (m:=k+1) (C:=2) (B:=1)
      (fun y _ => ((derivative (k+1) i y).sub (derivative k i y)).hasDerivWithinAt)
      (by simp [iterate]) ?_ hx
    intro y hy
    have hh (j : ℕ) :
        |coefficient (iterate (k+1)) y j - coefficient (iterate k) y j| ≤
          (2*y)^(k+1) / (k+1).factorial := by
      cases j with
      | zero => simp [coefficient]; positivity
      | succ j => exact (contract _ _).trans (by simpa only [norm_eq_abs] using ih j y hy)
    rw [rhs,rhs,norm_eq_abs,sub_sub_sub_comm, two_mul,mul_one]
    exact (abs_sub _ _).trans (add_le_add (hh _) (hh _))

end Kpz.Profile.Schur.Picard
