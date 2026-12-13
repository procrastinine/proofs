import Kpz.Profile.ScatterWardImaginary
import Kpz.Experiment.MeasurementSpectrum

/-!
# Inverse moments in a Hermitian eigenbasis

The squared Hilbert–Schmidt norms of the inverse and the positive
resolvent product are sums of scalar kernels on the same spectrum.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.Experiment

namespace Kpz.Profile.Scatter.Ward

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {A B V : Matrix ι ι ℂ} {Z R : Tensor ι d} {J : ℝ}

lemma inverse_diagonal (f : ι → ℝ) (h : B * diagonal (fun i => (f i:ℂ)) = 1) :
    B = diagonal (fun i => ((f i:ℂ)⁻¹)) := by
  have hu (i : ι) : (f i:ℂ) ≠ 0 := by
    intro he
    have ht := congrArg (fun M : Matrix ι ι ℂ => M i i) h
    rw [mul_diagonal, he, mul_zero, Matrix.one_apply_eq] at ht
    exact zero_ne_one ht
  apply (IsUnit.of_mul_eq_one B (mul_eq_one_comm.mp h)).mul_right_cancel
  rw [h, diagonal_mul_diagonal]
  ext i j
  simp [hu, Matrix.diagonal_apply, Matrix.one_apply]

lemma inverse_hn (hv : V.IsHermitian) (f : ι → ℝ)
    (ha : inChargeBasis hv A = diagonal (fun i => (f i:ℂ))) (hb : B * A = 1) :
    hn B ^ 2 = ∑ i, ((f i)⁻¹)^2 := by
  have hh := congrArg (inChargeBasis hv) hb
  rw [map_mul, ha, map_one] at hh
  rw [hn_sq, ← inChargeBasis_trace hv, map_mul, ← Matrix.star_eq_conjTranspose,
    map_star, Matrix.star_eq_conjTranspose, inverse_diagonal f hh, diagonal_conjTranspose,
    diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [← Complex.ofReal_inv, ← Complex.ofReal_mul, sq]

lemma inverse_square (hV : V.IsHermitian) (hu : IsUnit V) :
    hn (Ring.inverse V)^2 = ∑ i, ((hV.eigenvalues i)^2)⁻¹ := by
  simp_rw [← inv_pow]
  exact inverse_hn hV hV.eigenvalues (inChargeBasis_charge hV) (Ring.inverse_mul_cancel _ hu)

lemma Resolvent.product_inverse (h : Resolvent Z R (imag J)) (hZ : Zᴴ = Z) :
    R * Rᴴ * (Z * Z + ((J:ℂ)^2) • 1) = 1 := by
  have ht : Z * Z + ((J:ℂ)^2) • 1 = (Z - -imag J • 1) * (Z - imag J • 1) := by
    rw [neg_smul, sub_neg_eq_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
    rw [← sq (imag J), imag_sq]
    module
  rw [ht, ← Matrix.mul_assoc, Matrix.mul_assoc R Rᴴ, (h.starred hZ).left, Matrix.mul_one, h.left]

lemma Resolvent.product_hn (h : Resolvent Z R (imag J)) (hZ : Zᴴ = Z)
    (hv : (flatten Z).IsHermitian) :
    hn (flatten (R * Rᴴ))^2 = ∑ i, (((hv.eigenvalues i)^2 + J^2)⁻¹)^2 := by
  apply inverse_hn hv _ _ (show flatten (R * Rᴴ) * flatten (Z * Z + ((J:ℂ)^2) • 1) = 1 by
    rw [← map_mul, h.product_inverse hZ, map_one])
  rw [map_add, map_smul, map_one, map_mul, map_add, map_smul, map_one, map_mul,
    inChargeBasis_charge, diagonal_mul_diagonal]
  ext i j
  by_cases he : i = j
  · subst j
    simp [sq]
  simp [he]

end Kpz.Profile.Scatter.Ward
