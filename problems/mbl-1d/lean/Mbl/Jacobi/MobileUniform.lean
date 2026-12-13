module

public import Mbl.Jacobi.MobileSpacing

/-!
# A volume-independent exponent and base

Each sector can have up to n mobile sites. The sector count and even
the number of available field coordinates may grow exponentially in n.
Only the chosen bounds on these growth rates and the microscopic
constants enter the base.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace Mbl.Jacobi.Mobile

open Probability Memory.Ising

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
    (S : Ω → Mobile I) {κ η ρ β M s w F K : ℝ} {n : ℕ}
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- F controls the field count, K the sector count. -/
def volumeBase (F K M ρ κ η β s : ℝ) :=
  K * spinBase M (ρ / κ ^ β) β s + F * (2 * K) ^ 2 * (1 + 2 * ρ * (8 / η) ^ β)

/-- The base with the normalization of the threshold absorbed. -/
def uniformBase (F K M ρ κ η β s : ℝ) :=
  volumeBase F K M ρ κ η β s / scale κ η ^ spacingExponent β s

omit [Fintype I] [DecidableEq I] [DecidableEq Ω] in
lemma basis_card : Fintype.card (Basis S) = ∑ τ, 2 ^ (S τ).m := by
  simp [Basis, Config, Bits, Fintype.card_sigma]

omit [Fintype I] [DecidableEq I] [DecidableEq Ω] in
lemma basis_card_le (hm : ∀ τ, (S τ).m ≤ n)
    (hS : (Fintype.card Ω : ℝ) ≤ K ^ n) :
    (Fintype.card (Basis S) : ℝ) ≤ (2 * K) ^ n := by
  rw [basis_card, Nat.cast_sum]
  push_cast
  calc
    _ ≤ ∑ _ : Ω, (2 : ℝ) ^ n := sum_le_sum fun τ _ =>
      pow_le_pow_right₀ (by norm_num) (hm τ)
    _ = 2 ^ n * (Fintype.card Ω : ℝ) := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by rw [mul_pow]; gcongr

omit [DecidableEq I] [DecidableEq Ω] in
lemma cost_le (hn : 0 < n) (hm : ∀ τ, (S τ).m ≤ n)
    (hF : 0 ≤ F) (hi : (Fintype.card I : ℝ) ≤ F ^ n)
    (hK : 1 ≤ K) (hS : (Fintype.card Ω : ℝ) ≤ K ^ n)
    (hρ : 0 ≤ ρ) (hsβ : s < β) (hκ : 0 < κ) (hη : 0 < η) (hM : 1 ≤ M) :
    max 1 (cost S M ρ κ η β s) ≤ volumeBase F K M ρ κ η β s ^ n := by
  let b := spinBase M (ρ / κ ^ β) β s
  have hb : 1 ≤ b := spacingBase_ge_one 2 (by norm_num) hM (by positivity) hsβ
  have hbp : 0 ≤ b := zero_le_one.trans hb
  have hkp : 0 ≤ K := zero_le_one.trans hK
  have hw : (∑ τ, b ^ (S τ).m) ≤ (K * b) ^ n := by
    refine (sum_le_sum (s := univ) fun τ _ => pow_le_pow_right₀ hb (hm τ)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hS (pow_nonneg hbp _)
  let L := 2 * ρ * (8 / η) ^ β
  have hl : 0 ≤ L := by unfold L; positivity
  have hc : L ≤ (1 + L) ^ n := by
    refine (le_add_of_nonneg_left zero_le_one).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ (le_add_of_nonneg_right hl) hn
  have hd := basis_card_le S hm hS
  have hx : Fintype.card I * (2 * (Fintype.card (Basis S) : ℝ) ^ 2 * (ρ * (8 / η) ^ β)) ≤
      (F * (2 * K) ^ 2 * (1 + L)) ^ n := by
    calc
      _ = Fintype.card I * (Fintype.card (Basis S) : ℝ) ^ 2 * L := by unfold L; ring
      _ ≤ F ^ n * ((2 * K) ^ n) ^ 2 * (1 + L) ^ n := by gcongr
      _ = _ := by rw [pow_right_comm (2 * K) n 2, ← mul_pow, ← mul_pow]
  refine max_le (one_le_pow₀ ?_) ((add_le_add hw hx).trans
    (pow_add_pow_le (by positivity) (by positivity) hn.ne'))
  exact (one_le_mul_of_one_le_of_one_le hK hb).trans (le_add_of_nonneg_right
    (show 0 ≤ F * (2*K)^2 * (1+L) by positivity))

omit [DecidableEq I] [DecidableEq Ω] in
lemma powerLaw_cost_le (hn : 0 < n) (hm : ∀ τ, (S τ).m ≤ n)
    (hF : 0 ≤ F) (hi : (Fintype.card I : ℝ) ≤ F ^ n)
    (hK : 1 ≤ K) (hS : (Fintype.card Ω : ℝ) ≤ K ^ n)
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hκ : 0 < κ) (hη : 0 < η)
    (hM : 1 ≤ M) (hw : 0 < w) :
    powerLaw (max 1 (cost S M ρ κ η β s)) (spacingExponent β s) (w / scale κ η) ≤
      powerLaw (uniformBase F K M ρ κ η β s ^ n) (spacingExponent β s) w := by
  have hd := scale_pos hκ hη
  have ht : scale κ η ^ spacingExponent β s ≤ 1 :=
    Real.rpow_le_one hd.le (min_le_left _ _) (spacingExponent_pos hs hsβ).le
  have hpow : (scale κ η ^ spacingExponent β s) ^ n ≤ scale κ η ^ spacingExponent β s := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by positivity) ht hn
  have hh := cost_le S hn hm hF hi hK hS hρ hsβ hκ hη hM
  have h0 := zero_le_one.trans ((le_max_left _ _).trans hh)
  unfold powerLaw uniformBase
  rw [Real.div_rpow hw.le hd.le, div_pow, mul_div_left_comm]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (w ^ spacingExponent β s)]
  gcongr

/-- The joint physical gap and slope event costs at most C^n w^ν.
The only field assumptions are conditional concentration and a bound
on the resulting one-particle entries. -/
theorem physical_spacing_uniform
    (hn : 0 < n) (hm : ∀ τ, (S τ).m ≤ n)
    (hF : 0 ≤ F) (hi : (Fintype.card I : ℝ) ≤ F ^ n)
    (hK : 1 ≤ K) (hS : (Fintype.card Ω : ℝ) ≤ K ^ n)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hκ : 0 < κ) (ha : ∀ τ, (S τ).Active κ)
    (hη : 0 < η) (hg : ∀ τ σ, τ ≠ σ → (S τ).Separated (S σ) η)
    (hM : 1 ≤ M) (hbound : ∀ᵐ x ∂μ, Cutoff S M x) (hw : 0 < w) :
    μ {x | PhysicalTest (system_hermitian S) w w x} ≤
      powerLaw (uniformBase F K M ρ κ η β s ^ n) (spacingExponent β s) w :=
  (physical_spacing S hμ hρ hs hsβ hβ hκ ha hη hg hM hbound hw).trans
    (powerLaw_cost_le S hn hm hF hi hK hS hρ hs hsβ hκ hη hM hw)

/-- With one field per site the number of mobile sites is automatically
bounded by the volume. No restriction on interaction range is needed. -/
theorem physical_spacing_sites [Nonempty I]
    (hK : 1 ≤ K) (hS : (Fintype.card Ω : ℝ) ≤ K ^ Fintype.card I)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1)
    (hκ : 0 < κ) (ha : ∀ τ, (S τ).Active κ)
    (hη : 0 < η) (hg : ∀ τ σ, τ ≠ σ → (S τ).Separated (S σ) η)
    (hM : 1 ≤ M) (hbound : ∀ᵐ x ∂μ, Cutoff S M x) (hw : 0 < w) :
    μ {x | PhysicalTest (system_hermitian S) w w x} ≤
      powerLaw (uniformBase 2 K M ρ κ η β s ^ Fintype.card I) (spacingExponent β s) w :=
  physical_spacing_uniform S Fintype.card_pos (fun τ => (ha τ).card hκ) (by norm_num)
    (by exact_mod_cast (@Nat.lt_two_pow_self (Fintype.card I)).le) hK hS
    hμ hρ hs hsβ hβ hκ ha hη hg hM hbound hw

end Mbl.Jacobi.Mobile
