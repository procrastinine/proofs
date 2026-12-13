module

public import Mbl.Counting.QuasimodeBins
public import Mbl.Sun.Projection

/-!
# An extensive current supplies a lower bound on transfer variance

Pair the change of the measured energy with a test current J in
normalized trace. Moving the evolution onto J shows that only the
overlap of its derivative with the cut current can spoil the lower
bound. For an open box this derivative may consist of boundary terms.
The argument permits a nonzero overlap error on the entire interval.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Ballistic

open Matrix Finset MeasureTheory Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H J : Matrix K K ℂ}
    {s c δ C : ℝ}

/-- The derivative of the Heisenberg evolution at time zero. -/
def flux (H M : Matrix K K ℂ) := Complex.I • (H*M-M*H)

/-- The normalized real trace pairing as a linear map, for integrating
matrix-valued observables. -/
def pairMap (J : Matrix K K ℂ) : Matrix K K ℂ →ₗ[ℝ] ℝ where
  toFun := tracePair J
  map_add' := Mbl.Sun.pair_add J
  map_smul' := by
    intro r X
    rw [← Complex.coe_smul,Mbl.Sun.pair_real]
    rfl

/-- The integrated flux tested against any fixed observable equals
its pairing with the total change. -/
theorem integrated_pair (hH : H.IsHermitian) (J M : Matrix K K ℂ) (s : ℝ) :
    (∫ u in (0:ℝ)..s, tracePair J (orbit H (flux H M) u)) =
      tracePair J (orbit H M s - M) := by
  have hi := (Mbl.LateTime.orbit_continuous hH (flux H M)).intervalIntegrable
    (μ := volume) 0 s
  have he : (∫ u in (0:ℝ)..s, orbit H (flux H M) u) = orbit H M s - M := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := orbit H M) (fun u _ => mixedOrbit_hasDerivAt hH.isSelfAdjoint H M u) hi
    rw [orbit_zero] at h
    exact h
  have h := (pairMap J).toContinuousLinearMap.intervalIntegral_comp_comm hi
  rw [he] at h
  exact h

/-- Expressing the transfer variance in terms of the measured
distribution and the integrated flux. -/
theorem variance_pair (hH : H.IsHermitian) (hp : Projective P)
    (m : I → ℝ) (J : Matrix K K ℂ) (s : ℝ) :
    (∫ u in (0:ℝ)..s, tracePair J (orbit H (flux H (charge P m)) u))^2 ≤
      hsSq J * variance P m H s := by
  rw [integrated_pair hH,variance_eq hH hp,← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (Mbl.Sun.pair_cs _ _) 2).trans_eq
    (by rw [mul_pow,Real.sq_sqrt (hsSq_nonneg _),Real.sq_sqrt (hsSq_nonneg _)])

theorem shift_pair (hH : H.IsHermitian) (J A : Matrix K K ℂ) (t : ℝ) :
    tracePair J (orbit H A t) = tracePair A (orbit H J (-t)) := by
  have he : propagator H (-t) = star (propagator H t) := by
    rw [star_propagator hH.isSelfAdjoint,propagator,neg_smul,smul_neg]
  rw [tracePair_comm A (orbit H J (-t)),tracePair,tracePair,orbit,orbit,mixedOrbit,
    mixedOrbit,he,star_star,star_mul,star_mul,star_star,mul_assoc,← mul_assoc (star J),
    ← mul_assoc (star J * propagator H t),trace_mul_comm _ (star (propagator H t))]
  simp only [mul_assoc]

/-- A leakage bound on the evolved derivative of J suffices for
stability of its overlap with an observable A near the cut. -/
theorem pairing_stable (hH : H.IsHermitian) (J A : Matrix K K ℂ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ u ∈ Set.Icc (-t) 0, |tracePair A (orbit H (flux H J) u)| ≤ δ) :
    |tracePair J (orbit H A t) - tracePair J A| ≤ δ*t := by
  rw [shift_pair hH,tracePair_comm J A,← Mbl.Sun.pair_sub,← integrated_pair hH]
  have hl := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := -t) (f := fun u => tracePair A (orbit H (flux H J) u))
    (C := δ) (fun u hu => by
      rw [Set.uIoc_of_ge (neg_nonpos.mpr ht)] at hu
      rw [Real.norm_eq_abs]
      exact h u ⟨hu.1.le,hu.2⟩)
  simpa only [Real.norm_eq_abs,sub_zero,abs_neg,abs_of_nonneg ht] using hl

/-- If the test current keeps a pairing of fixed sign and size at
least c, while its mean square is at most Cs, then the transfer
variance is at least (c²/C)s. Either sign is allowed. -/
theorem variance_lower (hH : H.IsHermitian) (hp : Projective P)
    (m : I → ℝ) (hs : 0 < s) (hc : 0 ≤ c) (hC : 0 < C) (hJ : hsSq J ≤ C*s)
    (h : ∀ u ∈ Set.Icc 0 s, |tracePair J (orbit H (flux H (charge P m)) u) -
        tracePair J (flux H (charge P m))| ≤ δ)
    (h₀ : c+δ ≤ |tracePair J (flux H (charge P m))|) :
    c^2/C * s ≤ variance P m H s := by
  let j := flux H (charge P m)
  let f := fun u => tracePair J (orbit H j u)
  have hi : IntervalIntegrable f volume 0 s :=
    ((pairMap J).toContinuousLinearMap.continuous.comp
      (Mbl.LateTime.orbit_continuous hH _)).intervalIntegrable 0 s
  have ht : c*s ≤ |∫ u in (0:ℝ)..s, f u| := by
    rcases le_total 0 (tracePair J j) with hj | hj
    · rw [abs_of_nonneg hj] at h₀
      have hl : ∀ u ∈ Set.Icc 0 s, c ≤ f u := fun u hu => by
        have hx : -δ ≤ f u - tracePair J j := (abs_le.mp (h u hu)).1
        linarith
      have hh := intervalIntegral.integral_mono_on hs.le intervalIntegrable_const hi hl
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at hh
      exact hh.trans (le_abs_self _)
    · rw [abs_of_nonpos hj] at h₀
      have hl : ∀ u ∈ Set.Icc 0 s, f u ≤ -c := fun u hu => by
        have hx : f u - tracePair J j ≤ δ := (abs_le.mp (h u hu)).2
        linarith
      have hh := intervalIntegral.integral_mono_on hs.le hi intervalIntegrable_const hl
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
      linarith [neg_le_abs (∫ u in (0:ℝ)..s, f u)]
  have hvar : 0 ≤ variance P m H s := (variance_eq hH hp m s).symm ▸ hsSq_nonneg _
  have hl := pow_le_pow_left₀ (mul_nonneg hc hs.le) ht 2
  rw [sq_abs] at hl
  have hh := (hl.trans (variance_pair hH hp m J s)).trans
    (mul_le_mul_of_nonneg_right hJ hvar)
  apply (mul_le_mul_iff_right₀ (mul_pos hC hs)).mp
  convert hh using 1
  field_simp

/-- The input used for a nearly conserved extensive observable:
its time derivative, evolved backward, has small trace pairing with
the current at the measured cut. -/
theorem boundary_variance (hH : H.IsHermitian) (hp : Projective P)
    (m : I → ℝ) (hs : 0 < s) (hc : 0 ≤ c) (hC : 0 < C) (hJ : hsSq J ≤ C*s)
    (hδ : 0 ≤ δ)
    (h : ∀ u ∈ Set.Icc (-s) 0,
      |tracePair (flux H (charge P m)) (orbit H (flux H J) u)| ≤ δ)
    (h₀ : c+δ*s ≤ |tracePair J (flux H (charge P m))|) :
    c^2/C * s ≤ variance P m H s := by
  refine variance_lower hH hp m hs hc hC hJ ?_ h₀
  intro t ht
  refine le_trans (pairing_stable hH J _ ht.1 ?_) (mul_le_mul_of_nonneg_left ht.2 hδ)
  exact fun u hu => h u ⟨(neg_le_neg ht.2).trans hu.1,hu.2⟩

end Mbl.Counting.Ballistic
