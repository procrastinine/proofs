import Kpz.ThermalState.GibbsNorm

/-!
# Order comparisons for thermal weights

We use the operator order only for finite matrices. A bounded comparison
operator with a bounded inverse gives upper and lower order bounds on
its modulus squared. We also record the norm and order properties of
the thermal functional.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {A B H : Matrix ι ι ℂ} {c : ℝ}

theorem upper_of_norm (ha : Aᴴ = A) (hc : ‖A‖ ≤ c) : A ≤ c • (1 : Matrix ι ι ℂ) := by
  have hs := IsSelfAdjoint.le_algebraMap_norm_self A ha
  rw [Algebra.algebraMap_eq_smul_one] at hs
  exact hs.trans (smul_le_smul_of_nonneg_right hc zero_le_one)

theorem lower_of_norm (ha : Aᴴ = A) (hc : ‖A‖ ≤ c) : -(c • (1 : Matrix ι ι ℂ)) ≤ A := by
  have hs := IsSelfAdjoint.neg_algebraMap_norm_le_self A ha
  rw [Algebra.algebraMap_eq_smul_one] at hs
  exact (neg_le_neg (smul_le_smul_of_nonneg_right hc zero_le_one)).trans hs

theorem norm_of_upper (ha : 0 ≤ A) (hc : 0 ≤ c) (he : A ≤ c • (1 : Matrix ι ι ℂ)) :
    ‖A‖ ≤ c := by
  rw [← Algebra.algebraMap_eq_smul_one] at he
  exact (CStarAlgebra.norm_le_iff_le_algebraMap A hc ha).mpr he

theorem upper_sq (hc : ‖A‖ ≤ c) : Aᴴ * A ≤ c^2 • (1 : Matrix ι ι ℂ) := by
  have h := CStarAlgebra.star_mul_le_algebraMap_norm_sq A
  rw [Algebra.algebraMap_eq_smul_one, star_eq_conjTranspose] at h
  exact h.trans (smul_le_smul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) zero_le_one)

theorem lower_sq (hBA : B * A = 1) (hc : 0 < c) (hb : ‖B‖ ≤ c) :
    (c^2)⁻¹ • (1 : Matrix ι ι ℂ) ≤ Aᴴ * A := by
  have he := star_left_conjugate_le_conjugate (upper_sq hb) A
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc, hBA,
    conjTranspose_one, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at he
  simpa only [inv_smul_smul₀ (sq_pos_of_pos hc).ne'] using
    smul_le_smul_of_nonneg_left he (inv_nonneg.mpr (sq_nonneg c))

omit [DecidableEq ι] in
theorem sandwich_nonneg (ha : 0 ≤ A) (B : Matrix ι ι ℂ) : 0 ≤ Bᴴ * A * B :=
  star_left_conjugate_nonneg ha B

omit [DecidableEq ι] in
theorem sandwich_mono (ha : A ≤ B) (C : Matrix ι ι ℂ) : Cᴴ * A * C ≤ Cᴴ * B * C :=
  star_left_conjugate_le_conjugate ha C

theorem weight_nonneg (hH : Hᴴ = H) (β : ℝ) : 0 ≤ weight H β := by
  rw [← weight_factor H β hH]
  exact star_mul_self_nonneg _

omit [DecidableEq ι] in
theorem trace_nonneg (ha : 0 ≤ A) : 0 ≤ trace A :=
  (Matrix.nonneg_iff_posSemidef.mp ha).trace_nonneg

omit [DecidableEq ι] in
theorem trace_mono (h : A ≤ B) : trace A ≤ trace B := by
  rw [← sub_nonneg, ← trace_sub]
  exact trace_nonneg (sub_nonneg.mpr h)

theorem ofReal_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : (z.re : ℂ) = z := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp hz).2

theorem gibbs_nonnegative (hH : Hᴴ = H) (β : ℝ) (ha : 0 ≤ A) : 0 ≤ gibbs H β A := by
  have he := trace_nonneg (sandwich_nonneg ha (weight H (β/2)))
  rw [trace_mul_cycle, weight_conjTranspose H _ hH, ← weight_add, add_halves] at he
  have hp := trace_nonneg (weight_nonneg hH β)
  rw [gibbs, partition, ← ofReal_re_of_nonneg he, ← ofReal_re_of_nonneg hp,
    ← Complex.ofReal_div, Complex.nonneg_iff, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨div_nonneg (Complex.nonneg_iff.mp he).1 (Complex.nonneg_iff.mp hp).1, rfl⟩

theorem gibbs_mono (hH : Hᴴ = H) (β : ℝ) (h : A ≤ B) :
    gibbs H β A ≤ gibbs H β B := by
  rw [← sub_nonneg, ← gibbs_sub]
  exact gibbs_nonnegative hH β (sub_nonneg.mpr h)

theorem gibbs_real_smul (H : Matrix ι ι ℂ) (β c : ℝ) (A : Matrix ι ι ℂ) :
    gibbs H β (c • A) = c * gibbs H β A := by
  rw [← Complex.coe_smul, gibbs_smul]

theorem gibbs_real_one [Nonempty ι] (hH : Hᴴ = H) (β c : ℝ) :
    gibbs H β (c • (1 : Matrix ι ι ℂ)) = c := by
  rw [gibbs_real_smul, gibbs_one H β hH, mul_one]

theorem gibbs_ofReal [Nonempty ι] (hH : Hᴴ = H) (β : ℝ) (ha : Aᴴ = A) :
    ((gibbs H β A).re:ℂ) = gibbs H β A := by
  have hl := lower_of_norm ha (le_refl ‖A‖)
  have hz := sub_nonneg.mpr hl
  rw [sub_neg_eq_add] at hz
  have hs := ofReal_re_of_nonneg (gibbs_nonnegative hH β hz)
  rw [gibbs_add, gibbs_real_one hH, Complex.add_re, Complex.ofReal_re, Complex.ofReal_add] at hs
  exact add_right_cancel hs

end Kpz.ThermalState
