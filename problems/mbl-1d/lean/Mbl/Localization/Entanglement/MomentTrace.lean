module

public import Mbl.Localization.SpectralTest
public import Mathlib.Analysis.Matrix.Order

/-!
# A trace inequality for even moments

For Hermitian H and B and even total exponent, symmetrizing the two
powers of H removes the need to estimate individual factors in operator
norm. This is the point at which the sum of the squares of phase
derivatives can be used as a matrix variance.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate

namespace Moment

lemma ordered_powers {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (r s : ℕ) :
    x^r*y^s + x^s*y^r ≤ x^(r+s) + y^(r+s) := by
  rw [pow_add, pow_add]
  rcases le_total x y with h | h
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx h r))
      (sub_nonneg.mpr (pow_le_pow_left₀ hx h s))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h r))
      (sub_nonneg.mpr (pow_le_pow_left₀ hy h s))]

lemma paired_powers (x y : ℝ) {r s k : ℕ} (he : r+s = 2*k) :
    x^r*y^s + x^s*y^r ≤ x^(2*k) + y^(2*k) := by
  have h := ordered_powers (abs_nonneg x) (abs_nonneg y) r s
  rw [he, pow_mul, pow_mul, sq_abs, sq_abs, ← pow_mul, ← pow_mul] at h
  apply le_trans _ h
  simpa only [abs_mul, abs_pow] using add_le_add (le_abs_self (x^r*y^s)) (le_abs_self (x^s*y^r))

variable {K : Type*} [Fintype K] [DecidableEq K] {H B U : Matrix K K ℂ} {e : K → ℝ}

/-- Real trace of an alternating word with two insertions. -/
def word (H B : Matrix K K ℂ) (r s : ℕ) :=
  (trace (B * H^r * (B * H^s))).re

lemma word_comm (H B : Matrix K K ℂ) (r s : ℕ) : word H B r s = word H B s r := by
  rw [word, word, trace_mul_comm]

lemma word_expansion (hu : U ∈ unitary (Matrix K K ℂ)) (he : coords U H = realDiag e)
    (hb : B.IsHermitian) (r s : ℕ) :
    word H B r s =
      ∑ i, ∑ j, Complex.normSq (coords U B i j) * (e j ^ r * e i ^ s) := by
  rw [word, ← coords_trace hu, coords_mul hu, coords_mul hu, coords_mul hu,
    Generic.coords_pow hu, Generic.coords_pow hu, he, realDiag, diagonal_pow, diagonal_pow]
  simp only [trace, diag_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Pi.pow_apply, Pi.pow_apply,
    ← (coords_hermitian U hb).apply j i, Complex.star_def]
  have hz (z u v : ℂ) : z * u * (conj z * v) = (Complex.normSq z : ℂ) * (u*v) := by
    rw [← Complex.mul_conj]
    ring
  rw [hz, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The two insertions can be put next to one another at no cost. -/
theorem word_le (hh : H.IsHermitian) (hb : B.IsHermitian) {r s k : ℕ}
    (he : r+s = 2*k) :
    word H B r s ≤ (trace (B^2 * H^(2*k))).re := by
  have hu := hh.eigenvectorUnitary.property
  have hd := coords_spectral hh
  have h : word H B r s + word H B s r ≤ word H B (2*k) 0 + word H B 0 (2*k) := by
    simp only [word_expansion hu hd hb, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← mul_add, ← mul_add, pow_zero, pow_zero, mul_one, one_mul]
    exact mul_le_mul_of_nonneg_left (paired_powers _ _ he) (Complex.normSq_nonneg _)
  have hz : word H B 0 (2*k) = (trace (B^2 * H^(2*k))).re := by
    rw [word, pow_zero, mul_one, ← Matrix.mul_assoc, sq]
  rw [word_comm H B s r, word_comm H B (2*k) 0, hz] at h
  linarith

/-- Even trace moment of an unnormalized Hermitian matrix. -/
def moment (H : Matrix K K ℂ) (k : ℕ) : ℝ := (trace (H^(2*k))).re

lemma moment_eq (hh : H.IsHermitian) (k : ℕ) :
    moment H k = ∑ i, hh.eigenvalues i ^ (2*k) := by
  rw [moment, ← coords_trace hh.eigenvectorUnitary.property,
    Generic.coords_pow hh.eigenvectorUnitary.property, coords_spectral hh,
    realDiag, diagonal_pow, trace_diagonal, Complex.re_sum]
  simp only [Pi.pow_apply, ← Complex.ofReal_pow, Complex.ofReal_re]

lemma moment_nonneg (hh : H.IsHermitian) (k : ℕ) : 0 ≤ moment H k := by
  rw [moment_eq hh]
  exact sum_nonneg fun i _ => by rw [pow_mul]; positivity

theorem moment_dominates [Nonempty K] (hh : H.IsHermitian) (k : ℕ) :
    ‖H‖^(2*k) ≤ moment H k := by
  rw [moment_eq hh]
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |hh.eigenvalues i|) univ_nonempty
  have hu : ‖H‖ ≤ |hh.eigenvalues i| := by
    rw [← coords_norm hh.eigenvectorUnitary.property, coords_spectral hh,
      realDiag, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hi j (mem_univ _)
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) hu _)
  rw [pow_mul, sq_abs, ← pow_mul]
  exact single_le_sum (f := fun j => hh.eigenvalues j ^ (2*k))
    (fun j _ => by rw [pow_mul]; positivity) (mem_univ i)

end Moment

end Mbl.Localization.Entanglement
