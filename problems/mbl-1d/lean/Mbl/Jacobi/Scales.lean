module

public import Mbl.Jacobi.Tests

/-!
# Uniform scales for the two occupation tests

Let s be strictly between zero and the Hölder exponent β of the field
law. At scale z we test nested differences at z^β and separation products
at a constant to the power n times z. The first and second responses
therefore cannot all be smaller than z^(1+β). Two consecutive factors
z^s then control the slope and the value. Each source of error has the
same exponent sβ.
-/

@[expose] public section
noncomputable section

open Finset Function MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi

open Probability

variable {n L m : ℕ} {C M ρ β s σ z w r b : ℝ}

/-- Contribution of the two one-coordinate estimates. -/
def siteFactor (n L : ℕ) : ℝ :=
  let D := (OccupationSum.rankBound n L : ℝ)
  n * (2 * D) + n * (n * (4 * D ^ 2))

lemma siteFactor_nonneg (n L : ℕ) : 0 ≤ siteFactor n L := by
  unfold siteFactor
  dsimp only
  positivity

lemma testCost_scales (hρ : 0 ≤ ρ) (hz : 0 < z) (hr : 0 < r) (hb : 0 < b)
    (hw : w = r * z ^ s) (he : r = b * z ^ s) :
    m * testCost n L (powerLaw ρ β) w r b =
      powerLaw (m * siteFactor n L * ρ * 8 ^ β) (s * β) z := by
  have hw' : 8 * w / r = 8 * z ^ s := by rw [hw]; field_simp
  have he' : 8 * r / b = 8 * z ^ s := by rw [he]; field_simp
  unfold testCost powerLaw siteFactor
  dsimp only
  rw [hw', he', Real.mul_rpow (by norm_num : 0 ≤ (8 : ℝ)) (by positivity),
    Real.rpow_mul hz.le]
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow,
    ENNReal.ofReal_add, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  ring

/-- The rank bound costs at most an exponential per subset. -/
lemma rankBound_le (hn : 0 < n) :
    (OccupationSum.rankBound n L : ℝ) ≤ (16 ^ L : ℝ) ^ n := by
  unfold OccupationSum.rankBound
  push_cast
  have h : (4 : ℝ) ≤ 4 ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hn
  rw [pow_right_comm (16 : ℝ) L n]
  refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right h (by positivity)).trans ?_) L
  rw [← mul_pow]
  norm_num

/-- All site and subset counts, including the number m of requested
tests, are absorbed in this base. -/
def testBase (L : ℕ) (C ρ : ℝ) := 192 * (1 + ρ) * C * (16 ^ L) ^ 2

lemma testFactor_le (hn : 0 < n) (hC : 0 ≤ C) (hm : (m : ℝ) ≤ C ^ n)
    (hρ : 0 ≤ ρ) (hβ : β ≤ 1) :
    m * siteFactor n L * ρ * 8 ^ β ≤ testBase L C ρ ^ n := by
  let D := (OccupationSum.rankBound n L : ℝ)
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 1 ≤ D := by
    unfold D OccupationSum.rankBound
    push_cast
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
  have h1 : siteFactor n L ≤ 6 * (n : ℝ) ^ 2 * D ^ 2 := by
    have hp : 1 ≤ (n : ℝ) * D := one_le_mul_of_one_le_of_one_le hN hD
    have hh := le_mul_of_one_le_right (zero_le_one.trans hp) hp
    change n * (2 * D) + n * (n * (4 * D ^ 2)) ≤ _
    nlinarith
  have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (@Nat.lt_two_pow_self n).le
  have h3 : ρ ≤ (1 + ρ) ^ n := by
    refine (le_add_of_nonneg_left zero_le_one).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + ρ) hn
  have h4 : (48 : ℝ) ≤ 48 ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 48) hn
  have h5 : D ≤ ((16 : ℝ) ^ L) ^ n := rankBound_le hn
  have h6 := siteFactor_nonneg n L
  have h7 := Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 8) hβ
  have h8 : 0 ≤ D := zero_le_one.trans hD
  calc
    _ ≤ C ^ n * (6 * (n : ℝ) ^ 2 * D ^ 2) * ρ * 8 := by gcongr
    _ = 48 * ρ * C ^ n * (n : ℝ) ^ 2 * D ^ 2 := by ring
    _ ≤ 48 ^ n * (1 + ρ) ^ n * C ^ n * ((2 : ℝ) ^ n) ^ 2 *
        (((16 : ℝ) ^ L) ^ n) ^ 2 := by gcongr
    _ = _ := by
      rw [pow_right_comm (2 : ℝ) n 2, pow_right_comm ((16 : ℝ) ^ L) n 2,
        ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
      unfold testBase
      congr 1
      ring

private lemma powers_sum (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ n + b ^ n ≤ (a + b) ^ n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ, pow_succ, pow_succ, mul_add]
    gcongr <;> linarith

/-- The combined base depends on the law, entry bound, occupation count,
and list growth. It is independent of the size and the hopping entries. -/
def spacingBase (L : ℕ) (C M ρ β s : ℝ) :=
  4 * tailCost ρ β s + productBase (3 * M) ρ β s * Modes.jetCost M + testBase L C ρ

lemma jetCost_ge_one (hM : 1 ≤ M) : 1 ≤ Modes.jetCost M := by
  rw [Modes.jetCost_eq]
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hM)

lemma spacingBase_ge_one (L : ℕ) (hC : 0 ≤ C) (hM : 1 ≤ M)
    (hρ : 0 ≤ ρ) (hsβ : s < β) : 1 ≤ spacingBase L C M ρ β s := by
  have ht := one_le_tailCost hρ hsβ
  have hm := zero_le_one.trans hM
  have hj := zero_le_one.trans (jetCost_ge_one hM)
  unfold spacingBase testBase productBase
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (by linarith) (by positivity))
    (by positivity)


private lemma combined (hn : 0 < n) (hC : 0 ≤ C) (hm : (m : ℝ) ≤ C ^ n)
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hz : 0 < z) :
    powerLaw ((4 * tailCost ρ β s) ^ n) s (z ^ β) +
      powerLaw (productBase (3 * M) ρ β s ^ n) (s * β) (Modes.jetCost M ^ n * z) +
      powerLaw (m * siteFactor n L * ρ * 8 ^ β) (s * β) z ≤
    powerLaw (spacingBase L C M ρ β s ^ n) (s * β) z := by
  have ht := zero_le_one.trans (one_le_tailCost hρ hsβ)
  have hj := jetCost_ge_one hM
  have hp := zero_le_one.trans hj
  have hprod : 0 ≤ productBase (3 * M) ρ β s := by
    unfold productBase
    have : 0 ≤ M := zero_le_one.trans hM
    positivity
  have htest : 0 ≤ testBase L C ρ := by unfold testBase; positivity
  have hf := siteFactor_nonneg n L
  have hsb : s * β ≤ 1 := by
    have := mul_le_of_le_one_right hs hβ
    linarith
  have hz' : (z ^ β) ^ s = z ^ (s * β) := by rw [← Real.rpow_mul hz.le, mul_comm]
  have hj' := Real.rpow_le_self_of_one_le (one_le_pow₀ hj : 1 ≤ Modes.jetCost M ^ n) hsb
  unfold powerLaw
  rw [hz', Real.mul_rpow (by positivity : 0 ≤ Modes.jetCost M ^ n) hz.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc (productBase _ _ _ _ ^ n),
    ← add_mul, ← add_mul]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold spacingBase
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hj' (pow_nonneg hprod _)))
    (testFactor_le hn hC hm hρ hβ)).trans ?_
  rw [← mul_pow]
  exact (add_le_add (powers_sum hn (by positivity) (by positivity)) le_rfl).trans
    (powers_sum hn (by positivity) htest)

variable {J : Type*} {T : Finset J} {weights : J → Fin n → ℝ}
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]

/-- The two tests with separate, optimized scales. A coefficient of
magnitude at least σ fixes the normalization of each sum. All weights
and shifts in the list may be different. -/
theorem failure_scaled (A : Chain n)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hC : 0 ≤ C) (hm : (T.card : ℝ) ≤ C ^ n)
    (hσ : 0 < σ) (hd : ∀ t ∈ T, OccupationSum (weights t) L)
    (hn : ∀ t ∈ T, ∃ a, σ ≤ |weights t a|) (shift : J → ℝ) (hz : 0 < z) :
    μ {x | Failure A M T weights shift (σ * z ^ (1 + β + 2*s)) (σ * z ^ (1 + β + s)) x} ≤
      powerLaw (spacingBase L C M ρ β s ^ n) (s * β) z := by
  by_cases hN : n = 0
  · have h0 : IsEmpty (Fin n) := hN ▸ Fin.isEmpty
    apply le_trans (b := μ ∅) (measure_mono ?_) (by simp)
    rintro x ⟨_, hf⟩
    obtain ⟨t, ht, _⟩ := hf.resolve_left (not_not.mpr (injective_of_subsingleton _))
    obtain ⟨a, _⟩ := hn t ht
    exact isEmptyElim a
  have hb := hs.trans hsβ.le
  by_cases hz' : z ≤ 1
  · have hj := zero_lt_one.trans_le (jetCost_ge_one hM)
    have hr : σ * z ^ (1 + β + s) = σ * z ^ (1 + β) * z ^ s := by
      rw [Real.rpow_add hz _ s, mul_assoc]
    have hw : σ * z ^ (1 + β + 2 * s) = σ * z ^ (1 + β + s) * z ^ s := by
      rw [two_mul, ← add_assoc (1 + β), Real.rpow_add hz _ s, mul_assoc]
    have hr' : σ * z ^ (1 + β + s) ≤ σ * z ^ (1 + β) := by
      rw [hr]
      exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hz.le hz' hs)
    have hcost : Modes.jetCost M ^ n * z ^ (1 + β) =
        z ^ β * (Modes.jetCost M ^ n * z) := by
      rw [Real.rpow_add hz, Real.rpow_one]
      ring
    refine (failure_measure A hμ hρ hs hsβ hβ hM (by positivity)
      (Real.rpow_le_one hz.le hz' hb) (by positivity) (by positivity)
      hcost.le hσ hd hn shift (by positivity) (by positivity) hr').trans ?_
    rw [testCost_scales hρ hz (by positivity) (by positivity) hw hr]
    exact combined (Nat.pos_of_ne_zero hN) hC hm hρ hs hsβ hβ hM hz
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (spacingBase_ge_one _ hC hM hρ hsβ))
      (Real.one_le_rpow (le_of_not_ge hz') (mul_nonneg hs hb))

end Mbl.Jacobi
