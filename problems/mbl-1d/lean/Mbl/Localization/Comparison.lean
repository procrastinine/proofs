module

public import Mbl.Localization.Stability

/-!
# Stability of signed occupations

The sign of a real eigenvector has no physical significance. For two
normalized vectors with large center entries, the vector that cancels
those entries controls their distance after choosing signs. The
Majorana estimate then gives an operator-norm comparison of the two
signed occupations.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset Mbl.Memory

variable {I B : Type*} [DecidableEq I] [Fintype I] [CStarAlgebra B]
    {i : I} {u v : I → ℝ}

omit [DecidableEq I] in
theorem difference_sq (i : I) (hu : ∑ k, u k ^ 2 = 1) (hv : ∑ k, v k ^ 2 = 1) :
    ∑ k, difference i u v k ^ 2 =
      u i ^ 2 + v i ^ 2 - 2 * (u i * v i) * ∑ k, u k * v k := by
  calc
    _ = ∑ k, (u i ^ 2 * v k ^ 2 + v i ^ 2 * u k ^ 2 -
        2 * (u i * v i) * (u k * v k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold difference
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hu, hv, mul_one, mul_one]

omit [DecidableEq I] in
theorem signed_sq (hu : ∑ k, u k ^ 2 = 1) (hv : ∑ k, v k ^ 2 = 1)
    {s : ℝ} (hs : s * s = 1) :
    ∑ k, (u - s • v) k ^ 2 = 2 - 2 * s * ∑ k, u k * v k := by
  calc
    _ = ∑ k, (u k ^ 2 + (s * s) * v k ^ 2 - 2 * s * (u k * v k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hu, hv, hs]
      ring

theorem Concentrated.signed_distance (hu : Concentrated i u) (hv : Concentrated i v) :
    let s := nearestSign (u i * v i)
    (∑ k, (u - s • v) k ^ 2) ≤ (2 * ∑ k, |difference i u v k|) ^ 2 := by
  let s := nearestSign (u i * v i)
  have hs : |u i| * |v i| * s = u i * v i := by
    rw [← abs_mul]
    unfold s nearestSign
    split
    · next h => rw [abs_of_nonneg h, mul_one]
    · next h => rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hc : 1 / 4 ≤ |u i| * |v i| := by nlinarith [hu.center, hv.center]
  have he : |u i| * |v i| * (∑ k, (u - s • v) k ^ 2) ≤ ∑ k, difference i u v k ^ 2 := by
    rw [difference_sq i hu.unit hv.unit, signed_sq hu.unit hv.unit (nearestSign_sq _)]
    have ht := congrArg (fun a => a * ∑ k, u k * v k) hs
    nlinarith [sq_nonneg (|u i| - |v i|), sq_abs (u i), sq_abs (v i)]
  have ha := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (fun k _ => abs_nonneg (difference i u v k))
  simp only [sq_abs] at ha
  have hh := (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ ∑ k, (u - s • v) k ^ 2 by positivity)).trans (he.trans ha)
  change (∑ k, (u - s • v) k ^ 2) ≤ _
  rw [mul_pow]
  linarith

theorem CAR.wave_smul (F : CAR I B) (s : ℝ) (v : I → ℝ) :
    F.wave (s • v) = s • F.wave v := by
  simp only [CAR.wave, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, smul_smul]

/-- Comparing signed occupations does not require orienting the
eigenvectors consistently in parameter space. -/
theorem CAR.compare_charges (F : CAR I B) (hu : Concentrated i u) (hv : Concentrated i v) :
    ‖charge (F.wave u) - charge (F.wave v)‖ ≤ 4 * ∑ k, |difference i u v k| := by
  let s := nearestSign (u i * v i)
  have hs : s * s = 1 := nearestSign_sq _
  have hv' : ∑ k, (s • v) k ^ 2 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, show s ^ 2 = 1 from (sq s).trans hs,
      one_mul, hv.unit]
  have h := F.spin_distance hu.unit hv' (by positivity) (hu.signed_distance hv)
  rw [F.wave_smul, charge_signed _ hs] at h
  exact h.trans_eq (by ring)

end Mbl.Localization
