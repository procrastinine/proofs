module

public import Mbl.Memory.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The infinite-time plateau of spin autocorrelation

The time average is taken over the real interval from zero to `T`.
The formula and convergence estimate are valid for each finite Hamiltonian,
including one with degeneracies. A second formula identifies the loss of
memory with the minimum normalized mean square error of a conserved copy.
-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι]

/-- Transition weight between states of exactly equal energy. The labels
index an orthonormal eigenbasis, so this includes all off-diagonal
entries within each degenerate energy subspace. -/
def zeroWeight (E : ι → ℝ) (Y : Matrix ι ι ℂ) : ℝ :=
  (∑ i, ∑ j, if E i = E j then Complex.normSq (Y i j) else 0) / (Fintype.card ι : ℝ)

/-- The sum of transition weights divided by nonzero absolute frequency.
In Lean division by zero contributes zero, as desired on a resonant pair. -/
def inverseMoment (E : ι → ℝ) (Y : Matrix ι ι ℂ) : ℝ :=
  (∑ i, ∑ j, Complex.normSq (Y i j) / |E i - E j|) / (Fintype.card ι : ℝ)

theorem zeroWeight_nonneg (E : ι → ℝ) (Y : Matrix ι ι ℂ) :
    0 ≤ zeroWeight E Y := by
  unfold zeroWeight
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    (by positivity)
  split
  · exact Complex.normSq_nonneg _
  · rfl

theorem zeroWeight_le_hsSq (E : ι → ℝ) (Y : Matrix ι ι ℂ) :
    zeroWeight E Y ≤ hsSq Y := by
  rw [zeroWeight, hsSq_eq_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_) (by positivity)
  split
  · rfl
  · exact Complex.normSq_nonneg _

private theorem single_frequency_bound (a b w T : ℝ) (hw : 0 ≤ w) (hT : 0 < T) :
    |(∫ t in (0 : ℝ)..T, Real.cos (t * (a - b)) * w) / T -
      (if a = b then w else 0)| ≤ (w / |a - b|) / T := by
  by_cases h : a = b
  · subst b
    simp [hT.ne']
  · rw [ite_eq_right h, sub_zero, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_mul_right Real.cos (sub_ne_zero.mpr h),
      integral_cos, zero_mul, Real.sin_zero, sub_zero, smul_eq_mul,
      abs_div, abs_of_pos hT, abs_mul, abs_mul, abs_inv, abs_of_nonneg hw]
    apply div_le_div_of_nonneg_right _ hT.le
    calc
      _ ≤ |a - b|⁻¹ * 1 * w := by
        gcongr
        exact Real.abs_sin_le_one _
      _ = _ := by rw [mul_one, div_eq_mul_inv, mul_comm]

variable [DecidableEq ι]
variable {H U Z Q : Matrix ι ι ℂ} {E : ι → ℝ}

/-- Cesàro average of the tracial autocorrelation over real times. -/
def meanCorr (H Z : Matrix ι ι ℂ) (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, corr H Z t) / T

/-- The finite-time error is bounded by an inverse spectral moment
divided by the averaging time. -/
theorem meanCorr_error (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) (hZ : Z.IsHermitian) {T : ℝ} (hT : 0 < T) :
    |meanCorr H Z T - zeroWeight E (coords U Z)| ≤
      inverseMoment E (coords U Z) / T := by
  let f : ι → ι → ℝ → ℝ :=
    fun i j t => Real.cos (t * (E i - E j)) * Complex.normSq (coords U Z i j)
  have cf (i j : ι) : Continuous (f i j) := by unfold f; fun_prop
  have cs (i : ι) : Continuous (fun t => ∑ j, f i j t) := by unfold f; fun_prop
  have form : meanCorr H Z T =
      (∑ i, ∑ j, (∫ t in (0 : ℝ)..T, f i j t) / T) / (Fintype.card ι : ℝ) := by
    unfold meanCorr
    simp_rw [corr_eq_cos_sum hU hE hZ]
    change (∫ t in (0 : ℝ)..T, (∑ i, ∑ j, f i j t) / (Fintype.card ι : ℝ)) / T = _
    rw [intervalIntegral.integral_div, div_right_comm,
      intervalIntegral.integral_finsetSum (fun i _ => (cs i).intervalIntegrable _ _),
      Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => (cf i j).intervalIntegrable _ _),
      Finset.sum_div]
  rw [form, zeroWeight, inverseMoment, div_right_comm _ (Fintype.card ι : ℝ) T, ← sub_div,
    abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card ι) : 0 ≤ (Fintype.card ι : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
    single_frequency_bound _ _ _ _ (Complex.normSq_nonneg _) hT)

/-- In every eigenbasis the zero-frequency weight equals the actual
infinite-time limit of the autocorrelation average. -/
theorem meanCorr_tendsto (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) (hZ : Z.IsHermitian) :
    Tendsto (meanCorr H Z) atTop (𝓝 (zeroWeight E (coords U Z))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ ((tendsto_const_nhds (x := inverseMoment E (coords U Z))).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [Real.norm_eq_abs]
  exact meanCorr_error hU hE hZ hT

/-- The plateau using Mathlib's spectral decomposition of the Hamiltonian. -/
def plateau (hH : H.IsHermitian) (Z : Matrix ι ι ℂ) : ℝ :=
  zeroWeight hH.eigenvalues (coords (hH.eigenvectorUnitary : Matrix ι ι ℂ) Z)

theorem meanCorr_tendsto_plateau (hH : H.IsHermitian) (hZ : Z.IsHermitian) :
    Tendsto (meanCorr H Z) atTop (𝓝 (plateau hH Z)) :=
  meanCorr_tendsto hH.eigenvectorUnitary.property (coords_spectral hH) hZ

/-- The value does not depend on which orthonormal basis one uses
in degenerate eigenspaces. -/
theorem plateau_eq_zeroWeight (hH : H.IsHermitian) (hZ : Z.IsHermitian)
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E) :
    plateau hH Z = zeroWeight E (coords U Z) :=
  tendsto_nhds_unique (meanCorr_tendsto_plateau hH hZ) (meanCorr_tendsto hU hE hZ)

/-- A spectral projection in the space of observables. Each block of
equal-energy entries is retained in its entirety. -/
def invariantPart (U : Matrix ι ι ℂ) (E : ι → ℝ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  coords (star U) (Matrix.of fun i j => if E i = E j then coords U X i j else 0)

theorem coords_invariantPart (hU : U ∈ unitary (Matrix ι ι ℂ))
    (E : ι → ℝ) (X : Matrix ι ι ℂ) (i j : ι) :
    coords U (invariantPart U E X) i j = if E i = E j then coords U X i j else 0 := by
  have hinv (A : Matrix ι ι ℂ) : coords U (coords (star U) A) = A := by
    simpa only [star_star] using coords_inv (Unitary.star_mem hU) A
  rw [invariantPart, hinv, of_apply]

theorem invariantPart_commute (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) (X : Matrix ι ι ℂ) :
    Commute H (invariantPart U E X) := by
  apply sub_eq_zero.mp
  apply coords_injective hU
  ext i j
  rw [coords_commutator_apply hU hE, coords_invariantPart hU]
  by_cases h : E i = E j <;> simp [h, coords]

theorem hsSq_invariantPart (hU : U ∈ unitary (Matrix ι ι ℂ))
    (E : ι → ℝ) (X : Matrix ι ι ℂ) :
    hsSq (invariantPart U E X) = zeroWeight E (coords U X) := by
  rw [← coords_hsSq hU, hsSq_eq_sum, zeroWeight]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coords_invariantPart hU]
  split <;> simp

/-- An exact Pythagorean identity. The loss of zero-frequency weight is
the squared distance to the space of conserved observables. -/
theorem plateau_pythagoras (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) (hQ : Commute H Q) (X : Matrix ι ι ℂ) :
    hsSq (X - Q) = hsSq X - zeroWeight E (coords U X) +
      hsSq (invariantPart U E X - Q) := by
  rw [← coords_hsSq hU (X - Q), ← coords_hsSq hU X,
    ← coords_hsSq hU (invariantPart U E X - Q), coords_sub, coords_sub]
  simp only [hsSq_eq_sum, zeroWeight]
  rw [← sub_div, ← add_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, coords_invariantPart hU]
  by_cases h : E i = E j
  · simp [h]
  · simp [h, coords_zero_of_commute hU hE hQ h]

theorem plateau_deficit_le (hH : H.IsHermitian) (hQ : Commute H Q) (X : Matrix ι ι ℂ) :
    hsSq X - plateau hH X ≤ hsSq (X - Q) := by
  rw [plateau_pythagoras hH.eigenvectorUnitary.property (coords_spectral hH) hQ]
  exact le_add_of_nonneg_right (hsSq_nonneg _)

/-- The infinite-time bound for a spin sign improves the all-time
estimate by a factor of two. -/
theorem sign_plateau_deficit_le [Nonempty ι] (hH : H.IsHermitian) (hZ : Z.IsHermitian)
    (hZZ : Z * Z = 1) (hQ : Commute H Q) :
    1 - plateau hH Z ≤ hsSq (Z - Q) := by
  simpa only [hsSq_sign hZ hZZ] using plateau_deficit_le hH hQ Z

/-- There is an exact minimizer among all conserved observables. -/
theorem plateau_best_approximation (hH : H.IsHermitian) (X : Matrix ι ι ℂ) :
    ∃ Q, Commute H Q ∧ hsSq (X - Q) = hsSq X - plateau hH X ∧
      ∀ R, Commute H R → hsSq (X - Q) ≤ hsSq (X - R) := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hu : U ∈ unitary (Matrix ι ι ℂ) := hH.eigenvectorUnitary.property
  have he : coords U H = realDiag hH.eigenvalues := coords_spectral hH
  let Q := invariantPart U hH.eigenvalues X
  have hq : Commute H Q := invariantPart_commute hu he X
  have eq : hsSq (X - Q) = hsSq X - plateau hH X := by
    rw [plateau_pythagoras hu he hq X]
    change _ + hsSq (Q - Q) = _
    simp [hsSq, plateau, U]
  refine ⟨Q, hq, eq, fun R hr => ?_⟩
  rw [eq]
  exact plateau_deficit_le hH hr X

omit [DecidableEq ι] in
/-- The real Hilbert-space pairing in normalized trace. -/
def tracePair (A B : Matrix ι ι ℂ) : ℝ :=
  (trace (star A * B)).re / (Fintype.card ι : ℝ)

omit [DecidableEq ι] in
theorem tracePair_comm (A B : Matrix ι ι ℂ) : tracePair A B = tracePair B A := by
  have h : trace (star B * A) = star (trace (star A * B)) := by
    rw [← trace_conjTranspose, ← star_eq_conjTranspose, star_mul, star_star]
  rw [tracePair, tracePair, h, Complex.star_def, Complex.conj_re]

omit [DecidableEq ι] in
theorem hsSq_sub_smul (X Q : Matrix ι ι ℂ) (a : ℝ) :
    hsSq (X - a • Q) = hsSq X - 2 * a * tracePair X Q + a^2 * hsSq Q := by
  have h : (trace (star Q * X)).re = (trace (star X * Q)).re := by
    rw [← Complex.conj_re (trace (star X * Q)), ← Complex.star_def,
      ← trace_conjTranspose, ← star_eq_conjTranspose, star_mul, star_star]
  unfold hsSq tracePair
  rw [star_sub, star_smul, star_trivial a, sub_mul, mul_sub, mul_sub]
  simp only [smul_mul_assoc, mul_smul_comm, trace_sub, trace_smul, Complex.sub_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, h, sub_div, mul_div_assoc]
  ring

/-- Any conserved observable provides a quadratic lower bound. Unlike a
sign estimate this works for an arbitrary self-adjoint spin observable. -/
theorem plateau_quadratic_lower (hH : H.IsHermitian) (hQ : Commute H Q)
    (X : Matrix ι ι ℂ) (a : ℝ) :
    2 * a * tracePair X Q - a^2 * hsSq Q ≤ plateau hH X := by
  have h := plateau_deficit_le hH (hQ.smul_right a) X
  rw [hsSq_sub_smul] at h
  linarith

/-- Mazur's lower bound for the actual limiting time average, with a
conserved observable of positive mean square. -/
theorem plateau_mazur (hH : H.IsHermitian) (hQ : Commute H Q) (hp : 0 < hsSq Q)
    (X : Matrix ι ι ℂ) : (tracePair X Q)^2 / hsSq Q ≤ plateau hH X := by
  refine le_trans (b := 2 * (tracePair X Q / hsSq Q) * tracePair X Q -
    (tracePair X Q / hsSq Q)^2 * hsSq Q) ?_ (plateau_quadratic_lower hH hQ X _)
  apply le_of_eq
  field_simp
  ring

/-- A nonzero overlap with a conserved observable forces positive memory,
without a separate nonzero-norm assumption. -/
theorem plateau_pos_of_conserved_overlap (hH : H.IsHermitian) (hQ : Commute H Q)
    (h : tracePair Z Q ≠ 0) : 0 < plateau hH Z := by
  by_cases hq : hsSq Q = 0
  · have b := plateau_quadratic_lower hH hQ Z (tracePair Z Q)
    rw [hq, mul_zero, sub_zero] at b
    exact lt_of_lt_of_le (by nlinarith [sq_pos_of_ne_zero h]) b
  · have hp := lt_of_le_of_ne (hsSq_nonneg Q) (Ne.symm hq)
    exact lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero h) hp) (plateau_mazur hH hQ hp _)

/-- In particular, a local spin with nonzero overlap with the Hamiltonian
has strictly positive memory in the given finite volume. -/
theorem plateau_pos_of_energy_overlap (hH : H.IsHermitian) (h : tracePair Z H ≠ 0) :
    0 < plateau hH Z :=
  plateau_pos_of_conserved_overlap hH (Commute.refl H) h

end Mbl.Memory

