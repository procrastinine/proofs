import Kpz.ThermalState.Order
import Kpz.ThermalState.Kubo

/-!
# The midpoint Gibbs pairing

Evaluating the imaginary-time correlation at the middle of the strip
places equal positive weights on either side of the first observable.
This is the pairing that admits a positive transfer to a shorter
interval.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Kpz.Lax

/-- The unnormalized numerator of the midpoint pairing. -/
def midpointTrace (H : Matrix ι ι ℂ) (β : ℝ) (A B : Matrix ι ι ℂ) :=
  trace (weight H (β/2) * A * weight H (β/2) * B)

/-- The midpoint Gibbs pairing. -/
def midpoint (H : Matrix ι ι ℂ) (β : ℝ) (A B : Matrix ι ι ℂ) :=
  midpointTrace H β A B / partition H β

variable (H : Matrix ι ι ℂ) (β : ℝ) (A B C : Matrix ι ι ℂ)

theorem midpoint_comm : midpoint H β A B = midpoint H β B A := by
  rw [midpoint, midpoint, midpointTrace, midpointTrace, Matrix.mul_assoc _ (weight H (β/2)) B,
    trace_mul_comm, Matrix.mul_assoc _ (weight H (β/2)) A]

theorem midpoint_one : midpoint H β A 1 = gibbs H β A := by
  rw [midpoint, midpointTrace, Matrix.mul_one, trace_mul_cycle, ← weight_add, add_halves, gibbs]

theorem midpoint_one_left : midpoint H β 1 A = gibbs H β A := by
  rw [midpoint_comm, midpoint_one]

theorem midpoint_sub : midpoint H β (A-B) C = midpoint H β A C - midpoint H β B C := by
  simp only [midpoint, midpointTrace, Matrix.mul_sub, Matrix.sub_mul, trace_sub, sub_div]

theorem midpoint_add : midpoint H β (A+B) C = midpoint H β A C + midpoint H β B C := by
  simp only [midpoint, midpointTrace, Matrix.mul_add, Matrix.add_mul, trace_add, add_div]

theorem midpoint_smul (z : ℂ) : midpoint H β (z • A) B = z * midpoint H β A B := by
  simp only [midpoint, midpointTrace, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    smul_eq_mul, mul_div_assoc]

theorem midpoint_real_smul (r : ℝ) :
    midpoint H β (r • A) B = (r:ℂ) * midpoint H β A B := by
  rw [← Complex.coe_smul, midpoint_smul]

theorem midpoint_sum {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ) :
    midpoint H β (∑ j ∈ s, f j) B = ∑ j ∈ s, midpoint H β (f j) B := by
  simp only [midpoint, midpointTrace, Finset.mul_sum, Finset.sum_mul, trace_sum, Finset.sum_div]

theorem gibbs_as_midpoint :
    gibbs H β (A*B) = midpoint H β (imaginary H (-(β/2)) A) B := by
  rw [gibbs, midpoint, midpointTrace, imaginary, neg_neg]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (weight H (-(β/2))) (weight H (β/2)), weight_neg_mul,
    Matrix.mul_one, ← weight_add, add_halves]

theorem norm_midpointTrace (hH : Hᴴ = H) :
    ‖midpointTrace H β A B‖ ≤ ‖A‖ * ‖B‖ * (partition H β).re := by
  let W := weight H (β/2)
  have hW : Wᴴ = W := weight_conjTranspose H _ hH
  have hz : (partition H β).re = hr W ^ 2 := by rw [hr_sq, weight_factor H β hH, partition]
  have hmul (X : Matrix ι ι ℂ) : hr (X * W) ≤ ‖X‖ * hr W :=
    hr_mul_le (D := X) (norm_nonneg X)
      (fun v => Matrix.l2_opNorm_mulVec X ((EuclideanSpace.equiv ι ℂ).symm v)) W
  have h := Kpz.Lax.norm_trace_le (Aᴴ * W) (W * B)
  rw [conjTranspose_mul, hW, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, ← hr_conjTranspose (W * B), conjTranspose_mul, hW] at h
  refine h.trans ((mul_le_mul (hmul _) (hmul _) (hr_nonneg _) (mul_nonneg (norm_nonneg _)
    (hr_nonneg _))).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose, hz]
  exact le_of_eq (by ring)

theorem norm_midpoint [Nonempty ι] (hH : Hᴴ = H) :
    ‖midpoint H β A B‖ ≤ ‖A‖ * ‖B‖ := by
  have hp := partition_pos H β hH
  have he : ‖partition H β‖ = (partition H β).re := by
    have hz : ((partition H β).re:ℂ) = partition H β := by
      apply Complex.ext <;> simp [partition_im H β hH]
    conv_lhs => rw [← hz, Complex.norm_real, Real.norm_of_nonneg hp.le]
  rw [midpoint, norm_div, he, div_le_iff₀ hp]
  exact norm_midpointTrace H β A B hH

end Kpz.ThermalState
