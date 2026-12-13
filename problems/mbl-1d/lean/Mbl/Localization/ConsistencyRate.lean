module

public import Mbl.Localization.SingleMode
public import Mbl.Localization.Certified

/-!
# Error rate for comparing modes in nested volumes

A common core of radius R contains at most 2R+1 sites. The loss from
its level spacing can be absorbed in a further arbitrarily small power
of the hopping. This leaves a full exponential in R for the distance
between oriented modes.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

namespace Extension

variable {M ρ β s ε g η q δ : ℝ} {S : Finset ℤ} {R : ℕ}

/-- A weak-hopping estimate that absorbs the cost of the intermediate
volume used to compare two modes. -/
theorem Weak.growth_rate (h : Weak M ρ β s ε g) (hg : 0 < g) (hM : 0 ≤ M) (hε : 0 < ε) :
    2 * growth M (g ^ (ε / 16)) * g ^ (1 - ε) ≤ g ^ (1 - 2 * ε) := by
  have h1 := growth_one hM zero_lt_one le_rfl
  have h2 : 2 * growth M 1 ≤ 3 * growth M 1 ^ 4 :=
    mul_le_mul (by norm_num) (by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 4))
      (by linarith) (by norm_num)
  have hp : 2 * growth M 1 * g ^ (7 * ε / 8) ≤ 1 :=
    (mul_le_mul h2 (Real.rpow_le_rpow_of_exponent_ge hg h.one
      (by linarith : ε / 2 ≤ 7 * ε / 8)) (by positivity) (by positivity)).trans h.space
  have hh : growth M (g ^ (ε / 16)) = growth M 1 / g ^ (ε / 8) := by
    have he : (g ^ (ε / 16)) ^ (2 : ℕ) = g ^ (ε / 8) := by
      rw [← Real.rpow_mul_natCast hg.le]
      congr 1
      norm_num
      ring
    rw [← he]
    simp only [growth, div_one, div_pow, mul_div_assoc]
  have hid : g ^ (1 - ε) =
      g ^ (ε / 8) * g ^ (7 * ε / 8) * g ^ (1 - 2 * ε) := by
    rw [← Real.rpow_add hg, ← Real.rpow_add hg]
    congr 1
    ring
  rw [hh, hid, ← mul_div_assoc, ← mul_assoc, ← mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hg _).ne']
  exact mul_le_of_le_one_left (by positivity) hp

theorem modeCost_nonneg (n : ℕ) {κ : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ) :
    0 ≤ modeCost n κ δ := by unfold modeCost; positivity

theorem gap_cost (hM : 0 ≤ M) (hη : 0 < η) (hη' : η ≤ 1) (hδ : 0 ≤ δ)
    (hn : Fintype.card S ≤ 2 * (R + 1)) :
    modeCost (Fintype.card S) (gapSize S M η) δ ≤ 20 * δ * (2 * growth M η) ^ (R + 1) := by
  let n := Fintype.card S
  let c := (2 * M + 2) / η
  have hc : 1 ≤ c := (le_div_iff₀ hη).mpr (by linarith)
  have hc' := zero_le_one.trans hc
  have h4 : 1 ≤ 4 * c := by linarith
  have hn' : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (@Nat.lt_two_pow_self n).le
  have hb : (n : ℝ) ^ 2 * c ^ n ≤ (4 * c) ^ n := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' 2)
      (pow_nonneg hc' _)).trans_eq ?_
    rw [pow_right_comm (2 : ℝ) n 2, ← mul_pow]
    norm_num
  have h1 : modeCost n (gapSize S M η) δ = 2 * δ * (1 + 9 * ((n : ℝ) ^ 2 * c ^ n)) := by
    change 2 * (δ + ↑n * (9 * (↑n * δ) / (loss n M (η ^ n))⁻¹)) = _
    rw [div_inv_eq_mul, loss, ← div_pow]
    unfold c
    ring
  rw [h1]
  calc
    _ ≤ 20 * δ * (4 * c) ^ n := by
      have ht : 1 + 9 * ((n : ℝ) ^ 2 * c ^ n) ≤ 10 * (4 * c) ^ n := by
        linarith [one_le_pow₀ h4 (n := n)]
      exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * δ)).trans_eq (by ring)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_right₀ h4 hn) ?_) (by positivity)
      rw [pow_mul, show (4 * c) ^ 2 = 2 * growth M η by unfold growth c; ring]

/-- The final distance bound, with spatial exponent 1−2ε per site. -/
theorem modeCost_rate (hM : 0 ≤ M) (hg : 0 < g) (hε : 0 < ε)
    (hw : Weak M ρ β s ε g) (hq : g ^ (1 - ε) ≤ 1 / 17)
    (hn : Fintype.card S ≤ 2 * (R + 1)) :
    let q := g ^ (1 - ε)
    modeCost (Fintype.card S) (gapSize S M (g ^ (ε / 16)))
      (4 * q ^ (R + 1) / (1 - q)) ≤ 100 * (g ^ (1 - 2 * ε)) ^ (R + 1) := by
  let q := g ^ (1 - ε)
  have hd : 0 < 1 - q := by unfold q; linarith
  have hq' : 0 ≤ q := by unfold q; positivity
  have ht : 0 ≤ 4 * q ^ (R + 1) / (1 - q) := by positivity
  have hη : 0 < g ^ (ε / 16) := by positivity
  refine (gap_cost hM hη (Real.rpow_le_one hg.le hw.one (by positivity)) ht hn).trans ?_
  have h1 : 20 * (4 * q ^ (R + 1) / (1 - q)) ≤ 100 * q ^ (R + 1) := by
    rw [← mul_div_assoc, div_le_iff₀ hd]
    have h2 : 80 ≤ 100 * (1 - q) := by unfold q; linarith
    exact (by linarith [mul_le_mul_of_nonneg_right h2 (pow_nonneg hq' (R + 1))])
  have he := hw.growth_rate hg hM hε
  refine (mul_le_mul_of_nonneg_right h1 (by unfold growth; positivity)).trans ?_
  rw [mul_assoc, ← mul_pow, mul_comm q]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold growth; positivity) he _)
    (by norm_num)

end Extension

end Mbl.Localization
