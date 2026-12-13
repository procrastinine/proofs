module

public import Mbl.Limits.ConservedPart
public import Mbl.Limits.SignChoice

/-!
# Testing a projected spin against another conserved sign

In the eigenbasis of the projected spin only the diagonal expectations
of the second sign affect the overlap. Those expectations are bounded
by one in absolute value, and their sum fixes the number of plus signs
in the spectrum.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Matrix Mbl.Memory Finset
open scoped Matrix.Norms.L2Operator

namespace Signs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H Z U X S : Matrix ι ι ℂ}
    {a s : ι → ℝ}

/-- Diagonal expectations in a basis given by the columns of U. -/
def expectation (U X : Matrix ι ι ℂ) (i : ι) : ℝ := (coords U X i i).re

/-- Normalized trace of the absolute value of a Hermitian matrix. -/
def traceAbs (hx : X.IsHermitian) : ℝ :=
  (∑ i, |hx.eigenvalues i|) / (Fintype.card ι : ℝ)

lemma expectation_sum (hU : U ∈ unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    ∑ i, expectation U X i = (trace X).re := by
  rw [← coords_trace hU X]
  simp [trace, expectation, Complex.re_sum]

lemma expectation_diagonal (h : coords U X = realDiag a) : expectation U X = a := by
  funext i
  simp [expectation, h, realDiag]

lemma diagonal_trace (hU : U ∈ unitary (Matrix ι ι ℂ)) (ha : coords U X = realDiag a) :
    trace X = ↑(∑ i, a i) := by
  rw [← coords_trace hU, ha, realDiag, trace_diagonal, Complex.ofReal_sum]

lemma eigen_sign (hU : U ∈ unitary (Matrix ι ι ℂ)) (ha : coords U X = realDiag a)
    (hxx : X * X = 1) (i : ι) : a i * a i = 1 := by
  have he := congrArg (coords U) hxx
  rw [coords_mul hU, coords_one hU, ha, realDiag, diagonal_mul_diagonal] at he
  have hi := congrArg (fun Y : Matrix ι ι ℂ => Y i i) he
  simp only [diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul] at hi
  exact Complex.ofReal_eq_one.mp hi

/-- The number of positive eigenvalues of an involution is determined by
its trace and the ambient dimension. -/
lemma positive_count (hz : Z.IsHermitian) (hzz : Z * Z = 1) (ha : (trace Z).re = ∑ i, a i) :
    ∃ k : ℕ, ∑ i, (a i + 1) / 2 = (k : ℝ) := by
  classical
  have he := diagonal_trace hz.eigenvectorUnitary.property (coords_spectral hz)
  rw [he, Complex.ofReal_re] at ha
  let s := univ.filter fun i => hz.eigenvalues i = 1
  refine ⟨s.card, ?_⟩
  rw [← sum_div, sum_add_distrib, ← ha, ← sum_add_distrib, sum_div]
  have h (i : ι) : (hz.eigenvalues i + 1) / 2 =
      if hz.eigenvalues i = 1 then (1 : ℝ) else 0 := by
    have hi := eigen_sign hz.eigenvectorUnitary.property (coords_spectral hz) hzz i
    have hf : (hz.eigenvalues i - 1) * (hz.eigenvalues i + 1) = 0 := by nlinarith
    split
    · next hi' => rw [hi']; norm_num
    · next hi' => rw [(mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hi'), zero_div]
  simp_rw [h]
  rw [← sum_filter]
  simp [s]

/-- The full overlap can be computed in the eigenbasis of the conserved part. -/
theorem overlap (hH : H.IsHermitian) (hz : Z.IsHermitian)
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (ha : coords U (part hH Z) = realDiag a)
    (hx : Commute H X) :
    tracePair Z X = (∑ i, a i * expectation U X i) / (Fintype.card ι : ℝ) := by
  rw [tracePair, hz.isSelfAdjoint.star_eq, ← part_test hH Z hx, ← coords_trace hU,
    coords_mul hU, ha]
  simp [realDiag, trace, Matrix.diagonal_mul, expectation, Complex.re_sum]

theorem plateau_eq (hH : H.IsHermitian) (hz : Z.IsHermitian)
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (ha : coords U (part hH Z) = realDiag a) :
    plateau hH Z = (∑ i, a i * a i) / (Fintype.card ι : ℝ) := by
  rw [← part_sq, hsSq, (part_hermitian hH hz).isSelfAdjoint.star_eq,
    ← coords_trace hU, coords_mul hU, ha]
  simp [trace, realDiag, Complex.re_sum, diagonal_mul_diagonal]

variable [Nonempty ι]

lemma unitary_distance (hz : Z.IsHermitian) (hzz : Z * Z = 1)
    (hs : S ∈ unitary (Matrix ι ι ℂ)) :
    hsSq (Z - S) = 2 * (1 - tracePair Z S) := by
  have he : hsSq S = 1 := by
    rw [hsSq, (Unitary.mem_iff.mp hs).1, trace_one, Complex.natCast_re, div_self]
    positivity
  have h := hsSq_sub_smul Z S 1
  rw [one_smul, hsSq_sign hz hzz, he] at h
  linarith

lemma distance (hz : Z.IsHermitian) (hzz : Z * Z = 1)
    (hs : S.IsHermitian) (hss : S * S = 1) :
    hsSq (Z - S) = 2 * (1 - tracePair Z S) :=
  unitary_distance hz hzz (unitary_of_sign hs hss)

/-- A diagonal assignment attaining overlap at least the plateau has
squared error at most twice the missing memory. -/
lemma distance_bound (hH : H.IsHermitian) (hz : Z.IsHermitian) (hzz : Z * Z = 1)
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (ha : coords U (part hH Z) = realDiag a)
    (hc : Commute H (dressed U s)) (hs : ∀ i, s i * s i = 1)
    (hle : ∑ i, a i * a i ≤ ∑ i, a i * s i) :
    hsSq (Z - dressed U s) ≤ 2 * (1 - plateau hH Z) := by
  rw [distance hz hzz (dressed_hermitian _ _) (dressed_sq hU hs), overlap hH hz hU ha hc,
    expectation_diagonal (coords_dressed hU _), plateau_eq hH hz hU ha]
  gcongr

end Signs

end Mbl.Limits
