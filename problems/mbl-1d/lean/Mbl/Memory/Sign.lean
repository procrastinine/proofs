module

public import Mbl.Memory.Bounds

/-!
# Exact spins from conserved observables

A conserved Hermitian observable near a spin may have many distinct
eigenvalues. Rounding its spectrum to the nearest signs yields a spin
without disturbing any commutation relations. The operator error grows by
at most a factor of two, independently of the dimension or multiplicities.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z Q X U : Matrix ι ι ℂ} {E : ι → ℝ}

/-- A Hermitian involution is unitary. -/
theorem unitary_of_sign (hz : Z.IsHermitian) (hzz : Z * Z = 1) :
    Z ∈ unitary (Matrix ι ι ℂ) := by
  rw [Unitary.mem_iff, hz.isSelfAdjoint.star_eq]
  exact ⟨hzz, hzz⟩

/-- Nearest sign, with ties rounded upwards. -/
def nearestSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem nearestSign_sq (x : ℝ) : nearestSign x * nearestSign x = 1 := by
  unfold nearestSign
  split <;> norm_num

theorem nearestSign_error (x : ℝ) : |x - nearestSign x| = |(|x| - 1)| := by
  unfold nearestSign
  split
  · next h => rw [abs_of_nonneg h]
  · next h =>
    rw [abs_of_neg (lt_of_not_ge h), ← abs_neg (x - -1)]
    ring_nf

/-- Spectral calculus in an arbitrary orthonormal basis of eigenvectors. -/
def dressed (U : Matrix ι ι ℂ) (E : ι → ℝ) : Matrix ι ι ℂ :=
  coords (star U) (realDiag E)

theorem dressed_hermitian (U : Matrix ι ι ℂ) (E : ι → ℝ) :
    (dressed U E).IsHermitian := coords_hermitian _ (realDiag_hermitian _)

theorem coords_dressed (hU : U ∈ unitary (Matrix ι ι ℂ)) (E : ι → ℝ) :
    coords U (dressed U E) = realDiag E := by
  simpa only [star_star, dressed] using coords_inv (Unitary.star_mem hU) (realDiag E)

theorem dressed_sq (hU : U ∈ unitary (Matrix ι ι ℂ)) (he : ∀ i, E i * E i = 1) :
    dressed U E * dressed U E = 1 := by
  apply coords_injective hU
  simp only [coords_mul hU, coords_dressed hU, coords_one hU, realDiag,
    Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul, he, Complex.ofReal_one,
    Matrix.diagonal_one]

theorem dressed_commute (hU : U ∈ unitary (Matrix ι ι ℂ)) (f g : ι → ℝ) :
    Commute (dressed U f) (dressed U g) := by
  apply coords_injective hU
  simp only [coords_mul hU, coords_dressed hU, realDiag, Matrix.diagonal_mul_diagonal, mul_comm]

/-- A function of a Hermitian matrix inherits all its commutation relations,
including in degenerate eigenspaces. -/
theorem dressed_commute_of_commute (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U Q = realDiag E) (hX : Commute Q X) (f : ℝ → ℝ) :
    Commute (dressed U (fun i => f (E i))) X := by
  apply coords_injective hU
  ext i j
  rw [coords_mul hU, coords_mul hU, coords_dressed hU, realDiag, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases h : E i = E j
  · rw [h, mul_comm]
  · rw [coords_zero_of_commute hU hE hX h, zero_mul, mul_zero]

/-- A single row detects the distance from an eigenvalue to the unit circle. -/
theorem diag_unitary_distance (E : ι → ℝ) (hz : Z ∈ unitary (Matrix ι ι ℂ)) (i : ι) :
    |(|E i| - 1)| ≤ ‖realDiag E - Z‖ := by
  let P : Matrix ι ι ℂ := diagonal (Pi.single i 1)
  have hp : ‖P‖ = 1 := by simp [P, Matrix.l2_opNorm_diagonal, Pi.norm_single]
  have hmul : P * realDiag E = (E i : ℂ) • P := by
    rw [realDiag, show P = diagonal (Pi.single i 1) from rfl, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_smul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  have h' := abs_norm_sub_norm_le (P * realDiag E) (P * Z)
  rw [← mul_sub] at h'
  have hd := h'.trans (norm_mul_le _ _)
  simpa only [hmul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    CStarRing.norm_mul_mem_unitary _ hz, hp, mul_one, one_mul] using hd

theorem coords_unitary (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hz : Z ∈ unitary (Matrix ι ι ℂ)) : coords U Z ∈ unitary (Matrix ι ι ℂ) :=
  mul_mem (mul_mem (Unitary.star_mem hU) hz) hU

/-- Spectral rounding produces the nearest Hermitian sign in operator norm. -/
theorem rounded_distance (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U Q = realDiag E) (hz : Z ∈ unitary (Matrix ι ι ℂ)) :
    ‖Q - dressed U (fun i => nearestSign (E i))‖ ≤ ‖Q - Z‖ := by
  rw [← coords_norm hU, ← coords_norm hU (Q - Z), coords_sub, coords_sub, hE,
    coords_dressed hU]
  have h (i : ι) := diag_unitary_distance E (coords_unitary hU hz) i
  rw [realDiag, realDiag, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, nearestSign_error]
  exact h i

/-- Rounding a Hermitian observable to a spin preserves every symmetry and
costs at most a factor of two in distance to a given unitary. -/
theorem exists_rounded_sign (hq : Q.IsHermitian) (hz : Z ∈ unitary (Matrix ι ι ℂ)) :
    ∃ R : Matrix ι ι ℂ, R.IsHermitian ∧ R * R = 1 ∧
      (∀ X, Commute Q X → Commute R X) ∧ ‖Z - R‖ ≤ 2 * ‖Z - Q‖ := by
  have hu := hq.eigenvectorUnitary.property
  have he := coords_spectral hq
  refine ⟨_, dressed_hermitian _ _, dressed_sq hu (fun i => nearestSign_sq (hq.eigenvalues i)),
    (fun _ hx => dressed_commute_of_commute hu he hx nearestSign), ?_⟩
  rw [two_mul]
  have htri (R : Matrix ι ι ℂ) : ‖Z - R‖ ≤ ‖Z - Q‖ + ‖Q - R‖ := by
    simpa only [dist_eq_norm_sub] using dist_triangle Z Q R
  exact (htri _).trans
    (add_le_add le_rfl ((rounded_distance hu he hz).trans_eq (norm_sub_rev Q Z)))

/-- Two Hermitian signs at operator distance strictly less than two
are similar. This also fixes the multiplicities of their two eigenvalues. -/
theorem near_sign_similar (hz : Z.IsHermitian) (hzz : Z * Z = 1)
    (hqq : Q * Q = 1) (hd : ‖Z - Q‖ < 2) :
    ∃ U : (Matrix ι ι ℂ)ˣ, Q * (U : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) * Z := by
  let X := (1 / 2 : ℝ) • ((Z - Q) * Z)
  have hx : ‖X‖ < 1 := by
    rw [show X = (1 / 2 : ℝ) • ((Z - Q) * Z) from rfl, norm_smul,
      CStarRing.norm_mul_mem_unitary _ (unitary_of_sign hz hzz), Real.norm_of_nonneg (by norm_num)]
    linarith
  obtain ⟨U, hu⟩ := isUnit_one_sub_of_norm_lt_one hx
  refine ⟨U, ?_⟩
  rw [hu, mul_sub, sub_mul, mul_one, one_mul]
  have he₁ : Q * ((Z - Q) * Z) = Q - Z := by
    rw [← Matrix.mul_assoc, mul_sub, hqq, sub_mul, Matrix.mul_assoc, hzz, mul_one, one_mul]
  have he₂ : (Z - Q) * Z * Z = Z - Q := by rw [Matrix.mul_assoc, hzz, mul_one]
  dsimp only [X]
  rw [Matrix.mul_smul, Matrix.smul_mul, he₁, he₂]
  module

theorem near_sign_trace (hz : Z.IsHermitian) (hzz : Z * Z = 1)
    (hqq : Q * Q = 1) (hd : ‖Z - Q‖ < 2) : trace Q = trace Z := by
  obtain ⟨U, he⟩ := near_sign_similar hz hzz hqq hd
  have hc := congrArg (fun A : Matrix ι ι ℂ => trace (A * (↑(U⁻¹) : Matrix ι ι ℂ))) he
  rw [Matrix.mul_assoc, Units.mul_inv, mul_one, trace_mul_cycle, Units.inv_mul, one_mul] at hc
  exact hc

end Mbl.Memory
