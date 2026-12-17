import Kpz.ThermalState.Segments

/-!
# Two-sided domination at a single cut

Uniform bounds for restoring and removing the bond at half inverse
temperature control the Gibbs weights in operator order. Taking the
trace and using the reverse comparison for the partition functions
gives both directions for the normalized Gibbs states.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {H L : Obs d n} {β M : ℝ}

omit [NeZero d] in
theorem weight_le_of_factor (hH : Hᴴ = H) (hL : Lᴴ = L)
    (he : ‖weight H (β/2) * weight L (-(β/2))‖ ≤ M) :
    weight H β ≤ M^2 • weight L β := by
  have h := sandwich_mono (upper_sq he) (weight L (β/2))
  rw [← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc _ _ (weight L (β/2)),
    Matrix.mul_assoc _ (weight L (-(β/2))) (weight L (β/2)), weight_neg_mul,
    Matrix.mul_one, weight_factor _ _ hH, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    weight_factor _ _ hL] at h
  exact h

omit [NeZero d] in
theorem partition_comparison (h : weight H β ≤ M^2 • weight L β) :
    (partition H β).re ≤ M^2 * (partition L β).re := by
  have ht := trace_mono h
  rw [← Complex.coe_smul, trace_smul, smul_eq_mul] at ht
  have hr := (Complex.le_def.mp ht).1
  rwa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr

/-- Gibbs density relative to the ordinary matrix trace. -/
def normalizedWeight (H : Obs d n) (β : ℝ) := (partition H β).re⁻¹ • weight H β

theorem normalized_comparison (hH : Hᴴ = H) (hL : Lᴴ = L)
    (h : weight H β ≤ M^2 • weight L β) (hr : weight L β ≤ M^2 • weight H β) :
    normalizedWeight H β ≤ M^4 • normalizedWeight L β := by
  have hp := partition_pos H β hH
  have hq := partition_pos L β hL
  have hz := partition_comparison hr
  rw [normalizedWeight, normalizedWeight]
  refine (smul_le_smul_of_nonneg_left h (inv_nonneg.mpr hp.le)).trans ?_
  rw [smul_smul, smul_smul]
  refine smul_le_smul_of_nonneg_right ?_ (weight_nonneg hL _)
  rw [show M^4 = M^2 * M^2 by ring, mul_assoc, mul_comm _ (M^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
  rw [← div_eq_mul_inv, le_div_iff₀ hq, inv_mul_le_iff₀ hp, mul_comm]
  exact hz

omit [NeZero d] in
theorem normalized_trace (hH : Hᴴ = H) (β : ℝ) (A : Obs d n) :
    trace (normalizedWeight H β * A) = gibbs H β A := by
  have he : ((partition H β).re:ℂ) = partition H β := by
    apply Complex.ext <;> simp [partition_im H β hH]
  rw [normalizedWeight, ← Complex.coe_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.ofReal_inv, he, gibbs, div_eq_inv_mul]

omit [NeZero d] in
theorem square_comparison (hH : Hᴴ = H) (hL : Lᴴ = L)
    (h : normalizedWeight H β ≤ M^4 • normalizedWeight L β) (X : Obs d n) :
    (gibbs H β (Xᴴ * X)).re ≤ M^4 * (gibbs L β (Xᴴ * X)).re := by
  have ht := trace_mono (sandwich_mono h Xᴴ)
  rw [conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc X, trace_mul_comm X, Matrix.mul_assoc, ← Complex.coe_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul, normalized_trace hH, normalized_trace hL] at ht
  have hr := (Complex.le_def.mp ht).1
  rwa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr

variable (η : Bond d) (β : ℝ) (S : Finset (Fin n)) (j : Fin n)

theorem cut_weight_upper :
    weight (bondEnergy η S) β ≤ correctionBound η (β/2)^2 • weight (bondEnergy η (S.erase j)) β :=
  weight_le_of_factor (bondEnergy_herm _ _) (bondEnergy_herm _ _)
    (correction_norm η j S _ _ (erase_agrees S j))

theorem cut_weight_lower :
    weight (bondEnergy η (S.erase j)) β ≤ correctionBound η (β/2)^2 • weight (bondEnergy η S) β :=
  weight_le_of_factor (bondEnergy_herm _ _) (bondEnergy_herm _ _)
    (correction_norm η j _ S _ (fun x hx => (erase_agrees S j x hx).symm))

theorem cut_normalized_upper :
    normalizedWeight (bondEnergy η S) β ≤
      correctionBound η (β/2)^4 • normalizedWeight (bondEnergy η (S.erase j)) β :=
  normalized_comparison (bondEnergy_herm _ _) (bondEnergy_herm _ _)
    (cut_weight_upper η β S j) (cut_weight_lower η β S j)

theorem cut_normalized_lower :
    normalizedWeight (bondEnergy η (S.erase j)) β ≤
      correctionBound η (β/2)^4 • normalizedWeight (bondEnergy η S) β :=
  normalized_comparison (bondEnergy_herm _ _) (bondEnergy_herm _ _)
    (cut_weight_lower η β S j) (cut_weight_upper η β S j)

theorem cut_upper (X : Obs d (n+1)) :
    (gibbs (bondEnergy η S) β (Xᴴ * X)).re ≤
      correctionBound η (β/2)^4 * (gibbs (bondEnergy η (S.erase j)) β (Xᴴ * X)).re :=
  square_comparison (bondEnergy_herm _ _) (bondEnergy_herm _ _) (cut_normalized_upper η β S j) X

theorem cut_lower (X : Obs d (n+1)) :
    (gibbs (bondEnergy η (S.erase j)) β (Xᴴ * X)).re ≤
      correctionBound η (β/2)^4 * (gibbs (bondEnergy η S) β (Xᴴ * X)).re :=
  square_comparison (bondEnergy_herm _ _) (bondEnergy_herm _ _) (cut_normalized_lower η β S j) X

end Kpz.ThermalState
