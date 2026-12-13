module

public import Mbl.Limits.SignOverlap

/-!
# Nearest conserved signs

Rounding the conserved part gives a self-adjoint sign attaining the
minimum distance among all conserved unitaries. A second minimization
also preserves the multiplicities of the original spin, including
unequal multiplicities. Both minima are between the missing plateau
and twice that deficit.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Matrix Mbl.Memory Finset
open scoped Matrix.Norms.L2Operator

namespace Signs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H Z : Matrix ι ι ℂ}

/-- Exact trace-norm formula and two-sided memory comparison. The minimizer
commutes with every symmetry of the conserved part. -/
theorem conserved_sign (hH : H.IsHermitian) (hz : Z.IsHermitian) (hzz : Z * Z = 1) :
    ∃ S : Matrix ι ι ℂ, S.IsHermitian ∧ S * S = 1 ∧ Commute H S ∧
      (∀ X, Commute (part hH Z) X → Commute S X) ∧
      hsSq (Z - S) = 2 * (1 - traceAbs (part_hermitian hH hz)) ∧
      1 - plateau hH Z ≤ hsSq (Z - S) ∧ hsSq (Z - S) ≤ 2 * (1 - plateau hH Z) ∧
      ∀ X ∈ unitary (Matrix ι ι ℂ), Commute H X → hsSq (Z - S) ≤ hsSq (Z - X) := by
  let A := part hH Z
  have hA : A.IsHermitian := part_hermitian hH hz
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let a := hA.eigenvalues
  let s := fun i => nearestSign (a i)
  have hu : U ∈ unitary (Matrix ι ι ℂ) := hA.eigenvectorUnitary.property
  have ha : coords U (part hH Z) = realDiag a := coords_spectral hA
  have hs : ∀ i, s i * s i = 1 := fun _ => nearestSign_sq _
  have hsym (X : Matrix ι ι ℂ) (hx : Commute (part hH Z) X) : Commute (dressed U s) X :=
    dressed_commute_of_commute hu ha hx nearestSign
  have hc := (hsym H (part_commutes hH Z).symm).symm
  have he : hsSq (Z - dressed U s) = 2 * (1 - (∑ i, |a i|) / (Fintype.card ι : ℝ)) := by
    rw [distance hz hzz (dressed_hermitian _ _) (dressed_sq hu hs),
      overlap hH hz hu ha hc, expectation_diagonal (coords_dressed hu _),
      unrestricted_eq a]
  refine ⟨dressed U s, dressed_hermitian _ _, dressed_sq hu hs, hc, hsym, he,
    sign_plateau_deficit_le hH hz hzz hc, distance_bound hH hz hzz hu ha hc hs ?_, ?_⟩
  · rw [unrestricted_eq a]
    exact unrestricted a (part_eigen_bound hH hz hzz hu ha)
  · intro X hx hcx
    rw [he, unitary_distance hz hzz hx, overlap hH hz hu ha hcx]
    have hl := unrestricted a (b := expectation U X) (real_diagonal_bound hu hx)
    gcongr

/-- Trace-preserving minimization, for any initial multiplicities of plus
and minus eigenvalues. In the competing unitaries it is enough to fix just
the real part of the trace. -/
theorem matched_sign (hH : H.IsHermitian) (hz : Z.IsHermitian) (hzz : Z * Z = 1) :
    ∃ S : Matrix ι ι ℂ, S.IsHermitian ∧ S * S = 1 ∧ Commute H S ∧ trace S = trace Z ∧
      1 - plateau hH Z ≤ hsSq (Z - S) ∧ hsSq (Z - S) ≤ 2 * (1 - plateau hH Z) ∧
      ∀ X ∈ unitary (Matrix ι ι ℂ), Commute H X → (trace X).re = (trace Z).re →
        hsSq (Z - S) ≤ hsSq (Z - X) := by
  obtain ⟨U, hu, E, a, hE, ha⟩ := joint_pair hH (part_hermitian hH hz) (part_commutes hH Z)
  have ht := diagonal_trace hu ha
  rw [part_trace] at ht
  have ht' : (trace Z).re = ∑ i, a i := by rw [ht, Complex.ofReal_re]
  have hb := part_eigen_bound hH hz hzz hu ha
  obtain ⟨k, hk⟩ := positive_count hz hzz ht'
  obtain ⟨s, hs, hsum, hmax⟩ := prescribed hb hk
  have hc := commute_dressed hu hE s
  refine ⟨dressed U s, dressed_hermitian _ _, dressed_sq hu hs, hc, ?_,
    sign_plateau_deficit_le hH hz hzz hc,
    distance_bound hH hz hzz hu ha hc hs (hmax a hb rfl), ?_⟩
  · rw [diagonal_trace hu (coords_dressed hu s), hsum, ht]
  · intro X hx hcx htrace
    rw [distance hz hzz (dressed_hermitian _ _) (dressed_sq hu hs),
      overlap hH hz hu ha hc, expectation_diagonal (coords_dressed hu s),
      unitary_distance hz hzz hx, overlap hH hz hu ha hcx]
    have hl := hmax (expectation U X) (real_diagonal_bound hu hx)
      ((expectation_sum hu X).trans (htrace.trans ht'))
    gcongr

end Signs

end Mbl.Limits
