module

public import Mbl.Localization.SecondQuantization
public import Mbl.Localization.Dominant

/-!
# Quantitative transfer of one-particle localization to spins

The two real components of a fermionic mode are isometric, up to the
norm of the identity, to the underlying real wave function. Their
product gives the signed occupation. This controls the operator norm
in the whole many-body space by a single one-particle distance.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Mbl.Memory

variable {I B : Type*} [DecidableEq I] [Fintype I] [CStarAlgebra B]

/-- Self-adjoint Majorana operator of a fermionic mode. -/
def majorana (a : B) : B := star a + a

/-- The other Majorana operator, with the imaginary factor removed. -/
def partner (a : B) : B := star a - a

namespace CAR

variable (F : CAR I B)

theorem wave_sub (u v : I → ℝ) : F.wave (u - v) = F.wave u - F.wave v := by
  simp only [wave, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem wave_single (i : I) (s : ℝ) : F.wave (Pi.single i s) = s • F.c i := by
  simp [wave, Pi.single_apply, ite_smul]

theorem wave_square_zero (u : I → ℝ) : F.wave u * F.wave u = 0 := by
  have h : (2 : ℝ) • (F.wave u * F.wave u) = 0 := by
    rw [two_smul]
    conv_lhs =>
      lhs
      rhs
      rw [wave]
    conv_lhs =>
      rhs
      lhs
      rw [wave]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_add_distrib, ← smul_add, F.wave_anti, smul_zero, Finset.sum_const_zero]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem wave_mixed_self (u : I → ℝ) :
    F.wave u * star (F.wave u) + star (F.wave u) * F.wave u = (∑ i, u i ^ 2) • (1 : B) := by
  have hs : star (F.wave u) = ∑ i, u i • star (F.c i) := by
    simp only [wave, star_sum, star_smul, star_trivial]
  conv_lhs =>
    rw [hs]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_add_distrib, ← smul_add, F.wave_mixed, smul_smul, Finset.sum_smul, sq]

theorem majorana_sq (u : I → ℝ) :
    star (majorana (F.wave u)) * majorana (F.wave u) = (∑ i, u i ^ 2) • (1 : B) := by
  rw [majorana, star_add, star_star, add_mul, mul_add, mul_add, F.wave_square_zero,
    ← star_mul, F.wave_square_zero, star_zero, add_zero, zero_add, F.wave_mixed_self]

theorem partner_sq (u : I → ℝ) :
    star (partner (F.wave u)) * partner (F.wave u) = (∑ i, u i ^ 2) • (1 : B) := by
  rw [partner, star_sub, star_star, sub_mul, mul_sub, mul_sub, F.wave_square_zero,
    ← star_mul, F.wave_square_zero, star_zero, sub_zero, zero_sub, sub_neg_eq_add, F.wave_mixed_self]

private theorem component_bound {a : B} {D : ℝ} (hD : 0 ≤ D)
    (h : star a * a = D • (1 : B)) : ‖a‖ ^ 2 ≤ D := by
  have hone : ‖(1 : B)‖ ≤ 1 := by
    have hm := @CStarRing.norm_star_mul_self B _ _ _ 1
    rw [star_one, one_mul] at hm
    nlinarith
  rw [sq, ← CStarRing.norm_star_mul_self, h, norm_smul, Real.norm_of_nonneg hD]
  exact (mul_le_mul_of_nonneg_left hone hD).trans_eq (mul_one _)

theorem majorana_bound (u : I → ℝ) :
    ‖majorana (F.wave u)‖ ^ 2 ≤ ∑ i, u i ^ 2 :=
  component_bound (by positivity) (F.majorana_sq u)

theorem partner_bound (u : I → ℝ) :
    ‖partner (F.wave u)‖ ^ 2 ≤ ∑ i, u i ^ 2 :=
  component_bound (by positivity) (F.partner_sq u)

theorem factor (u : I → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    charge (F.wave u) = partner (F.wave u) * majorana (F.wave u) := by
  have hm := F.wave_mixed_self u
  rw [hu, one_smul] at hm
  rw [partner, majorana, sub_mul, mul_add, mul_add, F.wave_square_zero,
    ← star_mul, F.wave_square_zero, star_zero, zero_add, add_zero, charge, occupation,
    ← hm]
  abel

/-- In operator norm the signed occupations of two unit vectors differ
by at most twice their Euclidean distance. -/
theorem spin_distance {u v : I → ℝ} {δ : ℝ} (hu : ∑ i, u i ^ 2 = 1)
    (hv : ∑ i, v i ^ 2 = 1) (hd : 0 ≤ δ) (h : ∑ i, (u - v) i ^ 2 ≤ δ ^ 2) :
    ‖charge (F.wave u) - charge (F.wave v)‖ ≤ 2 * δ := by
  have hu' : ‖partner (F.wave u)‖ ≤ 1 :=
    le_of_sq_le_sq ((F.partner_bound u).trans_eq (by rw [hu, one_pow])) zero_le_one
  have hv' : ‖majorana (F.wave v)‖ ≤ 1 :=
    le_of_sq_le_sq ((F.majorana_bound v).trans_eq (by rw [hv, one_pow])) zero_le_one
  have hm := le_of_sq_le_sq ((F.majorana_bound (u - v)).trans h) hd
  have hp := le_of_sq_le_sq ((F.partner_bound (u - v)).trans h) hd
  rw [F.wave_sub, majorana, star_sub, sub_add_sub_comm] at hm
  rw [F.wave_sub, partner, star_sub, sub_sub_sub_comm] at hp
  rw [F.factor u hu, F.factor v hv]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (partner (F.wave u) * majorana (F.wave v)) _).trans ?_
  rw [← mul_sub, ← sub_mul, two_mul]
  exact add_le_add ((norm_mul_le _ _).trans
    ((mul_le_mul hu' hm (norm_nonneg _) zero_le_one).trans_eq (one_mul δ)))
    ((norm_mul_le _ _).trans
      ((mul_le_mul hp hv' (norm_nonneg _) hd).trans_eq (mul_one δ)))

end CAR

variable {H : Matrix I I ℝ}

/-- Distance from a mode to a site vector with the matching sign. -/
theorem Modes.signed_distance (U : Modes H) (i a : I) :
    (∑ j, (U.entry a - (Pi.single i (nearestSign (U.entry a i)) : I → ℝ)) j ^ 2) =
      2 - 2 * |U.entry a i| := by
  let u := U.entry a
  let v : I → ℝ := Pi.single i (nearestSign (u i))
  have he : ∑ j ∈ Finset.univ.erase i, (u - v) j ^ 2 =
      ∑ j ∈ Finset.univ.erase i, u j ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [v, (Finset.mem_erase.mp hj).1]
  have hs : ∑ j, u j ^ 2 = 1 := U.row_sum a
  change (∑ j, (u - v) j ^ 2) = 2 - 2 * |u i|
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), he,
    Finset.sum_erase_eq_sub (Finset.mem_univ i), hs, Pi.sub_apply]
  simp only [v, Pi.single_eq_same]
  rw [← sq_abs (u i - _), nearestSign_error, sq_abs]
  nlinarith [sq_abs (u i)]

theorem charge_signed (s : ℝ) (hs : s * s = 1) (a : B) : charge (s • a) = charge a := by
  simp only [charge, occupation, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
    smul_smul, hs, one_smul]

/-- A mode satisfying the tail inequality yields an exact integral of
motion close in operator norm to the original site spin. -/
theorem CAR.dominant_close (F : CAR I B) {U : Modes H} {i a : I} (h : U.Dominant i a) :
    ‖charge (F.c i) - charge ((F.rotate U).c a)‖ ≤ 2 * U.leakage i := by
  have hs : ∑ j, (Pi.single i (nearestSign (U.entry a i)) : I → ℝ) j ^ 2 = 1 := by
    simp [Pi.single_apply, ite_pow, sq, nearestSign_sq]
  have hc := F.spin_distance (U.row_sum a) hs (U.leakage_nonneg i)
    ((U.signed_distance i a).le.trans h.distance)
  rw [F.wave_single, charge_signed _ (nearestSign_sq _), norm_sub_rev] at hc
  exact hc

end Mbl.Localization
