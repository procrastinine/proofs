module

public import Mbl.Sun.Inheritance

/-!
# Trace pairings with the invariant part

The trace pairing of a projected observable with a disjoint spin is
bounded by the square root of the latter's memory deficit. This lets
us subtract the field energy of the distant spins at a summable cost.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Filter MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type*} [Fintype ι]

lemma pair_add (A B D : Matrix ι ι ℂ) :
    tracePair A (B+D) = tracePair A B + tracePair A D := by
  simp only [tracePair, mul_add, trace_add, Complex.add_re, add_div]

lemma pair_sub (A B D : Matrix ι ι ℂ) :
    tracePair A (B-D) = tracePair A B - tracePair A D := by
  simp only [tracePair, mul_sub, trace_sub, Complex.sub_re, sub_div]

lemma pair_real (A B : Matrix ι ι ℂ) (x : ℝ) :
    tracePair A ((x : ℂ) • B) = x * tracePair A B := by
  simp only [tracePair, mul_smul_comm, trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc]

lemma pair_cs (A B : Matrix ι ι ℂ) :
    |tracePair A B| ≤ Real.sqrt (hsSq A) * Real.sqrt (hsSq B) := by
  have hA := hsSq_nonneg A
  have hB := hsSq_nonneg B
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  by_cases h : hsSq B = 0
  · rw [h, mul_zero]
    by_cases ht : tracePair A B = 0
    · simp [ht]
    have b := hsSq_nonneg (A - ((hsSq A + 1) / tracePair A B) • B)
    rw [hsSq_sub_smul, h, mul_zero, add_zero, mul_assoc, div_mul_cancel₀ _ ht] at b
    linarith
  · have hp := lt_of_le_of_ne hB (Ne.symm h)
    have b := hsSq_nonneg (A - (tracePair A B / hsSq B) • B)
    rw [hsSq_sub_smul] at b
    field_simp at b
    linarith

variable [DecidableEq ι] {H Q Z Y : Matrix ι ι ℂ}

/-- The orthogonal projection onto the matrices commuting with H. -/
def project (hH : H.IsHermitian) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  invariantPart hH.eigenvectorUnitary hH.eigenvalues A

theorem project_commutes (hH : H.IsHermitian) (A : Matrix ι ι ℂ) :
    Commute H (project hH A) :=
  invariantPart_commute hH.eigenvectorUnitary.property (coords_spectral hH) A

theorem project_hs (hH : H.IsHermitian) (A : Matrix ι ι ℂ) :
    hsSq (project hH A) = plateau hH A :=
  hsSq_invariantPart hH.eigenvectorUnitary.property _ _

theorem project_error (hH : H.IsHermitian) (A : Matrix ι ι ℂ) :
    hsSq (A - project hH A) = hsSq A - plateau hH A := by
  rw [plateau_pythagoras hH.eigenvectorUnitary.property (coords_spectral hH)
    (project_commutes hH A)]
  change _ + hsSq (project hH A - project hH A) = _
  simp [hsSq, plateau]

omit [DecidableEq ι] in
lemma sub_pair (A B : Matrix ι ι ℂ) :
    hsSq (A-B) = hsSq A - 2 * tracePair A B + hsSq B := by
  simpa using hsSq_sub_smul A B 1

theorem project_pair (hH : H.IsHermitian) (hQ : Commute H Q) (A : Matrix ι ι ℂ) :
    tracePair (project hH A) Q = tracePair A Q := by
  have h := plateau_pythagoras hH.eigenvectorUnitary.property (coords_spectral hH) hQ A
  change hsSq (A-Q) = hsSq A - plateau hH A + hsSq (project hH A-Q) at h
  rw [sub_pair, sub_pair, project_hs] at h
  linarith

theorem project_adjoint (hH : H.IsHermitian) (A B : Matrix ι ι ℂ) :
    tracePair (project hH A) B = tracePair A (project hH B) := by
  rw [tracePair_comm, ← project_pair hH (project_commutes hH A),
    tracePair_comm, project_pair hH (project_commutes hH B)]

theorem plateau_of_deficit (hH : H.IsHermitian) (hY : Y.IsHermitian) {d : ℝ}
    (h : ∀ t, 1 - corr H Y t ≤ d) :
    1 - plateau hH Y ≤ d := by
  have hc : Continuous (corr H Y) := by
    rw [show corr H Y = _ from funext
      (corr_eq_cos_sum hH.eigenvectorUnitary.property (coords_spectral hH) hY)]
    fun_prop
  refine le_of_tendsto (tendsto_const_nhds.sub (meanCorr_tendsto_plateau hH hY)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have he := intervalIntegral.integral_mono_on hT.le
    (intervalIntegrable_const (c := 1-d)) (hc.intervalIntegrable _ _ (μ := volume))
    (fun t _ => by linarith [h t])
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at he
  have ha := (le_div_iff₀ hT).mpr he
  unfold meanCorr
  linarith

variable [Nonempty ι]

theorem project_vs_spin (hH : H.IsHermitian) (hZ : Z.IsHermitian) (hZZ : Z * Z = 1)
    (hY : Y.IsHermitian) (hYY : Y * Y = 1) (hd : tracePair Z Y = 0) {d : ℝ}
    (h : ∀ t, 1 - corr H Y t ≤ d) :
    |tracePair (project hH Z) Y| ≤ Real.sqrt d := by
  have hh := pair_cs Z (Y - project hH Y)
  rw [pair_sub, hd, zero_sub, abs_neg, hsSq_sign hZ hZZ, Real.sqrt_one, one_mul,
    project_error, hsSq_sign hY hYY] at hh
  rw [project_adjoint]
  exact hh.trans (Real.sqrt_le_sqrt (plateau_of_deficit hH hY h))

end Mbl.Sun
