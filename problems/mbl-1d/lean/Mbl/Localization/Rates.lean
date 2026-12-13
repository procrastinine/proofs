module

public import Mbl.Localization.Line

/-!
# Geometric scales for fixed hopping strength

Take the row hopping strength at most `t²` and the two determinant
thresholds equal to `t^(r+1)`. One power of `t` per shell pays for
division by the determinant, leaving another for attenuation. The
concentration exponent can be any positive number below the conditional
Hölder exponent.

-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Mbl.Probability

/-- Rate for the deterministic attenuation of an eigenfunction correlator. -/
def decayRate (M t : ℝ) := (2 * M + 2) ^ 2 * t

/-- Rate for a simultaneous resonance of two disjoint windows. -/
def failureRate (ρ β s t : ℝ) := 8 * (tailCost ρ β s) ^ 2 * t ^ s

variable {k l r : ℕ} {ρ β s M t : ℝ}

theorem decayRate_nonneg (M : ℝ) (ht : 0 ≤ t) : 0 ≤ decayRate M t := by
  unfold decayRate
  positivity

theorem failureRate_nonneg (ρ β s : ℝ) (ht : 0 ≤ t) : 0 ≤ failureRate ρ β s t := by
  unfold failureRate
  positivity

theorem price_geometric (hρ : 0 ≤ ρ) (hsβ : s < β) (ht : 0 < t)
    (hk : k ≤ 2 * r + 1) :
    price ρ β s (t ^ (r + 1)) k ≤
      ENNReal.ofReal (((tailCost ρ β s) ^ 2 * t ^ s) ^ (r + 1)) := by
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow, ← pow_mul, ← Real.rpow_natCast_mul ht.le, mul_comm ((r + 1 : ℕ) : ℝ),
    Real.rpow_mul_natCast ht.le]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_tailCost hρ hsβ) (by omega)) (by positivity)

theorem degree_cost (r : ℕ) : 2 * (4 * r + 3) ≤ 8 ^ (r + 1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ _ (r + 1)]
    omega

/-- Summing all threshold entrances only increases the exponential constant. -/
theorem pair_price (hρ : 0 ≤ ρ) (hsβ : s < β) (ht : 0 < t)
    (hk : k ≤ 2 * r + 1) (hl : l ≤ 2 * r + 1) :
    price ρ β s (t ^ (r + 1)) l * (2 * k + 1 : ℕ) +
      price ρ β s (t ^ (r + 1)) k * (2 * l + 1 : ℕ) ≤
        ENNReal.ofReal (failureRate ρ β s t ^ (r + 1)) := by
  let p := ((tailCost ρ β s) ^ 2 * t ^ s) ^ (r + 1)
  have hp : 0 ≤ p := by unfold p; positivity
  have hc : (2 * k + 1) + (2 * l + 1) ≤ 8 ^ (r + 1) :=
    (show (2 * k + 1) + (2 * l + 1) ≤ 2 * (4 * r + 3) by omega).trans (degree_cost _)
  refine (add_le_add (mul_le_mul_left (price_geometric hρ hsβ ht hl) _)
    (mul_le_mul_left (price_geometric hρ hsβ ht hk) _)).trans ?_
  rw [← mul_add, ← Nat.cast_add]
  refine (mul_le_mul_right (show (((2 * k + 1) + (2 * l + 1) : ℕ) : ℝ≥0∞) ≤
    ↑(8 ^ (r + 1) : ℕ) from Nat.cast_le.mpr hc) (ENNReal.ofReal p)).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hp]
  congr 1
  push_cast
  unfold failureRate p
  rw [mul_assoc 8, mul_pow (8 : ℝ), mul_comm]

theorem transfer_geometric (hM : 0 ≤ M) (ht : 0 < t)
    (hk : k ≤ 2 * r + 1) (hl : l ≤ 2) :
    (2 * M + 2) ^ k * (t ^ 2) ^ (r + 1) * l ≤
      t ^ (r + 1) * (2 * decayRate M t ^ (r + 1)) := by
  have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ 2 * M + 2)
    (show k ≤ 2 * (r + 1) by omega)
  calc
    _ ≤ (2 * M + 2) ^ (2 * (r + 1)) * (t ^ 2) ^ (r + 1) * (2 : ℝ) := by
      gcongr
      exact_mod_cast hl
    _ = _ := by
      unfold decayRate
      rw [pow_mul, mul_pow, ← pow_mul t, mul_comm 2 (r + 1), pow_mul t]
      ring

end Mbl.Localization
