module

public import Mbl.Memory.Trace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# The spectral representation of finite-volume spin memory

The formulas use an arbitrary orthonormal eigenbasis. Degenerate eigenspaces
are kept intact, so the formulas also apply to models with exact symmetries.
-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A diagonal Hermitian matrix given by its real diagonal. -/
def realDiag (f : ι → ℝ) : Matrix ι ι ℂ := diagonal (fun i => (f i : ℂ))

/-- The matrix of an observable in the basis of columns of `U`. -/
def coords (U X : Matrix ι ι ℂ) : Matrix ι ι ℂ := star U * X * U

variable {H U V Z Q : Matrix ι ι ℂ} {E : ι → ℝ}

theorem coords_spectral (hH : H.IsHermitian) :
    coords (hH.eigenvectorUnitary : Matrix ι ι ℂ) H = realDiag hH.eigenvalues := by
  simpa only [coords, realDiag, Unitary.conjStarAlgAut_star_apply, Function.comp_def,
    RCLike.ofReal_eq_complex_ofReal] using
    hH.conjStarAlgAut_star_eigenvectorUnitary

theorem coords_mul (hU : U ∈ unitary (Matrix ι ι ℂ)) (X Y : Matrix ι ι ℂ) :
    coords U (X * Y) = coords U X * coords U Y := by
  unfold coords
  rw [Matrix.mul_assoc (star U * X) U, ← Matrix.mul_assoc U,
    ← Matrix.mul_assoc U, (Unitary.mem_iff.mp hU).2, one_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem coords_sub (U X Y : Matrix ι ι ℂ) :
    coords U (X - Y) = coords U X - coords U Y := by
  simp only [coords, mul_sub, sub_mul]

omit [DecidableEq ι] in
theorem coords_star (U X : Matrix ι ι ℂ) :
    coords U (star X) = star (coords U X) := by
  simp only [coords, star_mul, star_star, Matrix.mul_assoc]

theorem coords_one (hU : U ∈ unitary (Matrix ι ι ℂ)) : coords U 1 = 1 := by
  rw [coords, mul_one, (Unitary.mem_iff.mp hU).1]

theorem coords_inv (hU : U ∈ unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    coords (star U) (coords U X) = X := by
  rw [coords, coords, star_star, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U,
    (Unitary.mem_iff.mp hU).2, one_mul, Matrix.mul_assoc, (Unitary.mem_iff.mp hU).2, mul_one]

theorem coords_injective (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    Function.Injective (coords U) :=
  Function.LeftInverse.injective (fun X => coords_inv hU X)

theorem coords_trace (hU : U ∈ unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    trace (coords U X) = trace X := by
  rw [coords, trace_mul_cycle, (Unitary.mem_iff.mp hU).2, one_mul]

theorem coords_hsSq (hU : U ∈ unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    hsSq (coords U X) = hsSq X := by
  rw [coords, hsSq_mul_unitary hU, hsSq_unitary_mul (Unitary.star_mem hU)]

theorem coords_norm (hU : U ∈ unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    ‖coords U X‖ = ‖X‖ := by
  rw [coords, CStarRing.norm_mul_mem_unitary _ hU,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)]

omit [DecidableEq ι] in
theorem coords_hermitian (U : Matrix ι ι ℂ) (hZ : Z.IsHermitian) :
    (coords U Z).IsHermitian := by
  change star (coords U Z) = _
  rw [← coords_star, hZ.isSelfAdjoint.star_eq]

theorem coords_propagator (hU : U ∈ unitary (Matrix ι ι ℂ)) (H : Matrix ι ι ℂ) (t : ℝ) :
    coords U (propagator H t) = propagator (coords U H) t := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : SemiconjBy (star U) H (coords U H) := by
    rw [SemiconjBy, coords, Matrix.mul_assoc (star U * H) U, (Unitary.mem_iff.mp hU).2,
      mul_one]
  have e := ((h.smul_right Complex.I).smul_right t).exp_right
  change star U * propagator H t = propagator (coords U H) t * star U at e
  rw [coords, e, Matrix.mul_assoc, (Unitary.mem_iff.mp hU).1, mul_one]

theorem coords_orbit (hU : U ∈ unitary (Matrix ι ι ℂ)) (H X : Matrix ι ι ℂ) (t : ℝ) :
    coords U (orbit H X t) = orbit (coords U H) (coords U X) t := by
  simp only [orbit, mixedOrbit, coords_mul hU, coords_star, coords_propagator hU]

theorem propagator_realDiag (E : ι → ℝ) (t : ℝ) :
    propagator (realDiag E) t =
      diagonal (fun i => Complex.exp ((t * E i : ℝ) * Complex.I)) := by
  rw [propagator, realDiag, ← diagonal_smul, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    ← Complex.exp_eq_exp_ℂ, Complex.ofReal_mul]
  congr 1
  ring

omit [Fintype ι] in
theorem star_diag (d : ι → ℂ) :
    star (diagonal d) = diagonal (fun i => star (d i)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp
  · simp [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]

/-- Evolution of a matrix element in an arbitrary orthonormal eigenbasis. -/
theorem coords_orbit_apply (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (X : Matrix ι ι ℂ) (t : ℝ) (i j : ι) :
    coords U (orbit H X t) i j =
      Complex.exp ((t * (E i - E j) : ℝ) * Complex.I) * coords U X i j := by
  rw [coords_orbit hU, hE, orbit, mixedOrbit, propagator_realDiag, star_diag,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem coords_commutator_apply (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (X : Matrix ι ι ℂ) (i j : ι) :
    coords U (H * X - X * H) i j =
      ((E i - E j : ℝ) : ℂ) * coords U X i j := by
  rw [coords_sub, coords_mul hU, coords_mul hU, hE, realDiag, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sub, sub_mul, mul_comm _ (E j : ℂ)]

theorem coords_zero_of_commute (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hQ : Commute H Q) {i j : ι} (hne : E i ≠ E j) : coords U Q i j = 0 := by
  have h := coords_commutator_apply hU hE Q i j
  rw [hQ.eq, sub_self, coords, mul_zero, zero_mul, Matrix.zero_apply] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast sub_ne_zero.mpr hne)

/-- The trace autocorrelation is a finite cosine transform with nonnegative
transition weights. The spectrum may have repeated eigenvalues. -/
theorem corr_eq_cos_sum (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) (hZ : Z.IsHermitian) (t : ℝ) :
    corr H Z t =
      (∑ i, ∑ j, Real.cos (t * (E i - E j)) * Complex.normSq (coords U Z i j)) /
        (Fintype.card ι : ℝ) := by
  rw [corr, ← coords_trace hU, coords_mul hU, trace, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hji : coords U Z j i = star (coords U Z i j) :=
    (congrArg (fun A : Matrix ι ι ℂ => A j i) (coords_hermitian U hZ).eq).symm
  rw [coords_orbit_apply hU hE, hji, mul_assoc, Complex.star_def, Complex.mul_conj,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re]

end Mbl.Memory

