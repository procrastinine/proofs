module

public import Mbl.Localization.Diagonalizer
public import Mbl.Localization.QuasiLocal

/-!
# Polarization of every state in the localized eigenbasis

A bound on the operator distance between the original and dressed signs
controls the probability of reading the wrong spin in each individual
eigenvector. The probability is quadratic in that distance. One common
unitary diagonalizes the Hamiltonian and realizes these bounds for all
good sites.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix MeasureTheory Mbl.Memory Mbl.Memory.Ising Mbl.Probability
open scoped ENNReal Matrix.Norms.L2Operator

variable {κ : Type*} [Fintype κ]

theorem column_mass (A : Matrix κ κ ℂ) (x : κ) :
    ((star A * A) x x).re = ∑ y, Complex.normSq (A y x) := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def, mul_comm,
    Complex.mul_conj, Complex.ofReal_re]

variable [DecidableEq κ]

theorem column_mass_le (A : Matrix κ κ ℂ) (x : κ) :
    ∑ y, Complex.normSq (A y x) ≤ ‖A‖ ^ 2 := by
  rw [← column_mass, sq, ← CStarRing.norm_star_mul_self]
  exact (Complex.re_le_norm _).trans (entry_le_opNorm _ _ _)

namespace Spin

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ} {i : I}
    {A H : Matrix I I ℝ} {W : Operator I} {M t ρ β s d ε : ℝ}

/-- Probability that the measured spin in column x disagrees with its label. -/
def wrongSpin (W : Operator I) (i : I) (x : Bits I) : ℝ :=
  ∑ y, if y i = x i then 0 else Complex.normSq (W y x)

/-- Exact identity relating the probability of an error to the polarization
of a column of any unitary. -/
theorem polarization_identity (hW : W ∈ unitary (Operator I)) (i : I) (x : Bits I) :
    1 - spin i x * (coords W (siteZ i) x x).re = 2 * wrongSpin W i x := by
  have hn : 1 = ∑ y, Complex.normSq (W y x) := by
    rw [← column_mass, (Unitary.mem_iff.mp hW).1]
    simp
  rw [hn, coords, Matrix.mul_assoc, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, wrongSpin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [siteZ, realDiag, Matrix.diagonal_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Complex.star_def, mul_left_comm, mul_comm _ (W y x),
    Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  cases hx : x i <;> cases hy : y i <;> simp [spin, hx, hy] <;> ring

/-- The norm error in a sign controls the wrong-spin probability in
every column separately. -/
theorem wrongSpin_le {Q : Operator I} (hW : W ∈ unitary (Operator I))
    (hq : coords W Q = siteZ i) (hd : ‖siteZ i - Q‖ ≤ ε) (x : Bits I) :
    wrongSpin W i x ≤ ε ^ 2 / 4 := by
  have he : Q * W = W * siteZ i := by
    rw [← hq, coords, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (Unitary.mem_iff.mp hW).2, one_mul]
  have hm : ∑ y, Complex.normSq (((siteZ i - Q) * W) y x) = 4 * wrongSpin W i x := by
    rw [wrongSpin, Finset.mul_sum, sub_mul, he]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.sub_apply, siteZ, realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
      mul_comm (W y x), ← sub_mul, ← Complex.ofReal_sub, Complex.normSq_mul,
      Complex.normSq_ofReal]
    cases hx : x i <;> cases hy : y i <;> norm_num [spin, hx, hy]
  have h := column_mass_le ((siteZ i - Q) * W) x
  rw [hm, CStarRing.norm_mul_mem_unitary _ hW] at h
  linarith [h.trans (pow_le_pow_left₀ (norm_nonneg _) hd 2)]

/-- Joint conclusions at a site in one and the same complete eigenbasis. -/
structure Polarized (p : I → ℤ) (H : Matrix I I ℝ) (W Q : Operator I) (i : I) (d : ℝ) :
    Prop where
  memory : SpinMemory (exchange H) (siteZ i) Q (spinError d)
  localSign : QuasiLocalSign p i Q d
  readout : ∀ x, wrongSpin W i x ≤ spinError d ^ 2 / 4
  polarization : ∀ x, 1 - spin i x * (coords W (siteZ i) x x).re ≤ spinError d ^ 2 / 2

theorem Diagonalizes.polarized {hp : Function.Injective p} {U : Modes H}
    (hW : Diagonalizes hp U W) (ha : PathMatrix p H)
    (hl : LocalizedAt p i U d) (hd : 0 ≤ d) (hd' : d < 1 / 17) :
    Polarized p H W (dressedSpin hp U i) i d := by
  have hm := memory_of_localized hp ha hl hd hd'
  have he := wrongSpin_le hW.unitary (hW.sign i) hm.distance
  refine ⟨hm, quasiLocal_of_localized hp hl hd hd', he, fun x => ?_⟩
  rw [polarization_identity hW.unitary]
  linarith [he x]

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- Every column of a single particle-number-preserving diagonalizer has
the expected spin at the chosen site up to a quadratic error. The same
sample event gives all-time memory and quasi-locality. -/
theorem exchange_polarization (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : PathMatrix p A) (hA : A.IsHermitian)
    (ht : 0 < t) (ht' : t ≤ 1) (h : Hopping A (t ^ 2))
    (hb : failureRate ρ β s t < 1) (hd : decayRate M t < 1 / 17)
    (hm : ∀ᵐ x ∂μ, DiagonalBound A x M) (i : I) :
    let b := failureRate ρ β s t
    μ {x | ¬ Polarized p (A + diagonal x)
      (diagonalizer hp (path_diagonal ha x) (modeBasis hA x))
      (observable hp hA x i) i (decayRate M t)} ≤ ENNReal.ofReal (4 * b / (1 - b)) := by
  refine (measure_mono ?_).trans (anderson hμ hρ hs hsβ hp ha ht ht' h hb hm i)
  intro x hx
  exact ⟨modeBasis hA x, fun hl => hx
    ((diagonalizer_spec hp (path_diagonal ha x) (modeBasis hA x)).polarized
      (path_diagonal ha x) hl (decayRate_nonneg _ ht.le) hd)⟩

end Spin

end Mbl.Localization
