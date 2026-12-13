module

public import Mbl.Memory.Dynamics
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Spin memory in normalized trace

For a matrix on a nonzero finite-dimensional quantum system,
`hsSq X` is the expectation of `X* X` in normalized trace. The memory
`corr H Z t` is the real part of the infinite-temperature autocorrelation.
When `Z` is a self-adjoint sign, the autocorrelation is already real and
its deficit is exactly half the mean square distance from the initial spin.
-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι]

/-- Normalized, squared Hilbert-Schmidt norm. -/
def hsSq (A : Matrix ι ι ℂ) : ℝ := (trace (star A * A)).re / (Fintype.card ι : ℝ)

theorem hsSq_eq_sum (A : Matrix ι ι ℂ) :
    hsSq A = (∑ i, ∑ j, Complex.normSq (A i j)) / (Fintype.card ι : ℝ) := by
  rw [hsSq, trace_mul_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]

theorem hsSq_nonneg (A : Matrix ι ι ℂ) : 0 ≤ hsSq A := by
  rw [hsSq_eq_sum]
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) (by positivity)

variable [DecidableEq ι]

theorem hsSq_unitary_mul {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ))
    (A : Matrix ι ι ℂ) : hsSq (U * A) = hsSq A := by
  rw [hsSq, star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star U),
    (Unitary.mem_iff.mp hU).1, one_mul, hsSq]

theorem hsSq_mul_unitary {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ))
    (A : Matrix ι ι ℂ) : hsSq (A * U) = hsSq A := by
  rw [hsSq, star_mul, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, (Unitary.mem_iff.mp hU).2, one_mul, hsSq]

/-- The squared distance between two observables specified in different
orthonormal bases is a sum of squared differences of the labels, weighted
by the transition probabilities between the two bases. -/
theorem hsSq_dressed_sub {U V : Matrix ι ι ℂ}
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (hV : V ∈ unitary (Matrix ι ι ℂ))
    (f g : ι → ℝ) :
    hsSq (U * diagonal (fun i => (f i : ℂ)) * star U -
          V * diagonal (fun i => (g i : ℂ)) * star V) =
      (∑ i, ∑ j, (f i - g j)^2 * Complex.normSq ((star U * V) i j)) /
        (Fintype.card ι : ℝ) := by
  have eq (D E : Matrix ι ι ℂ) :
      star U * (U * D * star U - V * E * star V) * V =
        D * (star U * V) - (star U * V) * E := by
    rw [mul_sub, sub_mul, ← Matrix.mul_assoc (star U) (U * D),
      ← Matrix.mul_assoc (star U) U, (Unitary.mem_iff.mp hU).1, one_mul,
      Matrix.mul_assoc D, Matrix.mul_assoc (star U) (V * E * star V),
      Matrix.mul_assoc (V * E), (Unitary.mem_iff.mp hV).1, mul_one,
      Matrix.mul_assoc]
  rw [← hsSq_unitary_mul (Unitary.star_mem hU), ← hsSq_mul_unitary hV, eq,
    hsSq_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm _ (g j : ℂ), ← sub_mul,
    ← Complex.ofReal_sub, Complex.normSq_mul, Complex.normSq_ofReal, sq]

/-- Each matrix entry is bounded by the Euclidean operator norm. -/
theorem entry_le_opNorm (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ ι := WithLp.toLp 2 (Pi.single j 1)
  have h := (PiLp.norm_apply_le (toEuclideanCLM (𝕜 := ℂ) (n := ι) A e) i).trans
    ((toEuclideanCLM (𝕜 := ℂ) (n := ι) A).le_opNorm e)
  rw [ofLp_toEuclideanCLM, l2_opNorm_toEuclideanCLM] at h
  simpa [e, mulVec_single_one] using h

variable [Nonempty ι]

theorem hsSq_le_sq_opNorm (A : Matrix ι ι ℂ) : hsSq A ≤ ‖A‖ ^ 2 := by
  rw [hsSq, div_le_iff₀ (by positivity), trace, Complex.re_sum]
  calc
    _ ≤ ∑ _i : ι, ‖star A * A‖ := Finset.sum_le_sum fun i _ =>
      (Complex.re_le_norm _).trans (entry_le_opNorm _ i i)
    _ = _ := by simp [CStarRing.norm_star_mul_self, sq, mul_comm]

omit [Nonempty ι] in
/-- The parallelogram identity, in the normalized trace norm squared. -/
theorem hsSq_parallelogram (A B : Matrix ι ι ℂ) :
    hsSq (A + B) + hsSq (A - B) = 2 * hsSq A + 2 * hsSq B := by
  have eq : star (A + B) * (A + B) + star (A - B) * (A - B) =
      star A * A + star A * A + (star B * B + star B * B) := by
    rw [star_add, star_sub]
    noncomm_ring
  unfold hsSq
  rw [← add_div, ← Complex.add_re, ← trace_add, eq]
  simp only [trace_add, Complex.add_re, add_div]
  ring

omit [Nonempty ι] in
theorem hsSq_sub_le (A B : Matrix ι ι ℂ) :
    hsSq (A - B) ≤ 2 * hsSq A + 2 * hsSq B := by
  linarith [hsSq_parallelogram A B, hsSq_nonneg (A + B)]

omit [Nonempty ι] in
theorem hsSq_orbit {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (X : Matrix ι ι ℂ) (t : ℝ) :
    hsSq (orbit H X t) = hsSq X := by
  have hu := propagator_unitary hH.isSelfAdjoint t
  rw [orbit, mixedOrbit, hsSq_mul_unitary (Unitary.star_mem hu), hsSq_unitary_mul hu]

/-- Real infinite-temperature autocorrelation at time `t`. -/
def corr (H Z : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  (trace (orbit H Z t * Z)).re / (Fintype.card ι : ℝ)

variable {H Z Q : Matrix ι ι ℂ}

omit [Nonempty ι] in
theorem orbit_hermitian (H : Matrix ι ι ℂ) (hZ : Z.IsHermitian) (t : ℝ) :
    (orbit H Z t).IsHermitian := by
  change star (orbit H Z t) = orbit H Z t
  simp only [orbit, mixedOrbit, star_mul, star_star, hZ.isSelfAdjoint.star_eq, Matrix.mul_assoc]

omit [Nonempty ι] in
theorem corr_isReal (H : Matrix ι ι ℂ) (hZ : Z.IsHermitian) (t : ℝ) :
    (trace (orbit H Z t * Z)).im = 0 := by
  have h : star (trace (orbit H Z t * Z)) = trace (orbit H Z t * Z) := by
    rw [← trace_conjTranspose, ← star_eq_conjTranspose, star_mul, hZ.isSelfAdjoint.star_eq,
      (orbit_hermitian H hZ t).isSelfAdjoint.star_eq, trace_mul_comm]
  have h' := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at h'
  linarith

theorem hsSq_sign (hZ : Z.IsHermitian) (hZZ : Z * Z = 1) : hsSq Z = 1 := by
  rw [hsSq, hZ.isSelfAdjoint.star_eq, hZZ, trace_one, Complex.natCast_re]
  exact div_self (by positivity)

/-- For a self-adjoint sign the deficit is half the mean square motion. -/
theorem corr_deficit_eq (hH : H.IsHermitian) (hZ : Z.IsHermitian) (hZZ : Z * Z = 1)
    (t : ℝ) : 1 - corr H Z t = hsSq (orbit H Z t - Z) / 2 := by
  have eq : hsSq (orbit H Z t - Z) = hsSq (orbit H Z t) + hsSq Z - 2 * corr H Z t := by
    unfold hsSq corr
    rw [star_sub, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub,
      hZ.isSelfAdjoint.star_eq, (orbit_hermitian H hZ t).isSelfAdjoint.star_eq,
      trace_mul_comm Z (orbit H Z t)]
    simp only [Complex.sub_re, sub_div]
    ring
  rw [eq, hsSq_orbit hH, hsSq_sign hZ hZZ]
  ring

/-- An exact conserved copy close in normalized Hilbert-Schmidt norm
controls the autocorrelation at every time. No gap condition is needed. -/
theorem corr_deficit_le_hsSq (hH : H.IsHermitian) (hZ : Z.IsHermitian)
    (hZZ : Z * Z = 1) (hQ : Commute H Q) (t : ℝ) :
    1 - corr H Z t ≤ 2 * hsSq (Z - Q) := by
  have eq : orbit H Z t - Z = orbit H (Z - Q) t - (Z - Q) := by
    rw [orbit_sub, orbit_eq_of_commute hH.isSelfAdjoint hQ]
    abel
  rw [corr_deficit_eq hH hZ hZZ, eq]
  have b := hsSq_sub_le (orbit H (Z - Q) t) (Z - Q)
  rw [hsSq_orbit hH] at b
  linarith

/-- A quantitative bound for approximate conserved spins in operator norm. -/
theorem corr_deficit_le_commutator (hH : H.IsHermitian) (hZ : Z.IsHermitian)
    (hZZ : Z * Z = 1) (Q : Matrix ι ι ℂ) (t : ℝ) :
    1 - corr H Z t ≤ (2 * ‖Z - Q‖ + |t| * ‖H * Q - Q * H‖)^2 / 2 := by
  rw [corr_deficit_eq hH hZ hZZ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (hsSq_le_sq_opNorm _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (motion_le hH.isSelfAdjoint Z Q t) 2)

end Mbl.Memory

