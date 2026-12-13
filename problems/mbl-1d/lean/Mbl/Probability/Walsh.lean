module

public import Mbl.Probability.Diagonal

/-!
# Limited level attraction for spin products

For a finite set of spins, give every nonempty product of longitudinal
Pauli matrices its own random coefficient. Its amplitude may be exponentially
small in the length of the interval containing the product. Any fixed
Hermitian interaction, including noncommuting transverse terms, is allowed.
-/

@[expose] public section
noncomputable section

open Finset Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Probability.Walsh

/-- A nonempty subset of the sites, represented by its indicator. -/
abbrev Mask (Λ : Type*) := {m : Λ → Bool // m ≠ fun _ => false}

variable {Λ : Type*} [Fintype Λ]

/-- The one-site factor in the product of longitudinal Pauli matrices. -/
def factor (m x : Bool) : ℝ := if m then (if x then -1 else 1) else 1

/-- The diagonal of the product selected by the mask m. -/
def product (m x : Λ → Bool) : ℝ := ∏ i, factor (m i) (x i)

@[simp] lemma abs_product (m x : Λ → Bool) : |product m x| = 1 := by
  have hab (m x) : |factor m x| = 1 := by cases m <;> cases x <;> simp [factor]
  simp [product, abs_prod, hab]

@[simp] lemma constant_product (x : Λ → Bool) :
    product (fun _ => false) x = 1 := by simp [product, factor]

variable [DecidableEq Λ]

/-- Summing the two local factors independently gives zero as soon as the
configurations disagree at one site. -/
lemma product_orthogonal (x y : Λ → Bool) :
    ∑ m, product m x * product m y =
      if x = y then (2 : ℝ) ^ Fintype.card Λ else 0 := by
  have hf (a b : Bool) :
      (∑ m, factor m a * factor m b) = if a = b then (2 : ℝ) else 0 := by
    cases a <;> cases b <;> norm_num [Fintype.sum_bool, factor]
  simp only [product, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Λ) (m : Bool) => factor m (x i) * factor m (y i))]
  simp only [hf]
  split
  next he => simp [he]
  next he =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- The constant character supplies the scalar term, so no random variable
is needed for the empty product. -/
lemma orthogonal (x y : Λ → Bool) :
    1 + ∑ m : Mask Λ, product m.val x * product m.val y =
      if x = y then (2 : ℝ) ^ Fintype.card Λ else 0 := by
  let z : Λ → Bool := fun _ => false
  let f (m : Λ → Bool) := product m x * product m y
  have hs : ∑ m ∈ univ.erase z, f m = ∑ m : Mask Λ, f m.val :=
    sum_subtype (univ.erase z) (p := fun m => m ≠ z) (by simp) f
  have h := add_sum_erase univ f (mem_univ z)
  have hz : f z = 1 := by simp [f, z]
  rw [hz, hs] at h
  exact h.trans (product_orthogonal x y)

lemma card_mask_le : Fintype.card (Mask Λ) ≤ 2 ^ Fintype.card Λ := by
  simpa only [Fintype.card_fun, Fintype.card_bool] using
    Fintype.card_subtype_le (fun m : Λ → Bool => m ≠ fun _ => false)

/-- The expansion cost is at most the largest reciprocal amplitude. -/
lemma span {a : Mask Λ → ℝ} {K : ℝ} (hK : 0 < K) (ha : ∀ m, 1 ≤ K * |a m|) :
    DiagonalSpan (fun m x => a m * product m.val x) K := by
  have hn (m) : a m ≠ 0 := by
    intro hz
    have hh := ha m
    rw [hz, abs_zero, mul_zero] at hh
    exact one_pos.not_ge hh
  refine diagonalSpan_of_orthogonal (by positivity) hn orthogonal ?_
  intro b
  calc
    _ ≤ ∑ _ : Mask Λ, K := by
      refine sum_le_sum fun m _ => ?_
      rw [abs_product, div_le_iff₀ (abs_pos.mpr (hn m))]
      exact ha m
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_mask_le (Λ := Λ)) hK.le

/-- A spin Hamiltonian with arbitrary fixed Hermitian part A and all the
longitudinal Pauli products as random perturbations. -/
def model (A : Matrix (Λ → Bool) (Λ → Bool) ℂ) (a : Mask Λ → ℝ) (x : Mask Λ → ℝ) :=
  hamiltonian A (fun m => realDiag fun y => a m * product m.val y) x

lemma hermitian {A : Matrix (Λ → Bool) (Λ → Bool) ℂ} (hA : A.IsHermitian)
    (a x : Mask Λ → ℝ) : (model A a x).IsHermitian :=
  hamiltonian_hermitian hA (fun _ => realDiag_hermitian _) x

variable {μ : Measure (Mask Λ → ℝ)} [IsProbabilityMeasure μ]
  {A : Matrix (Λ → Bool) (Λ → Bool) ℂ} {a : Mask Λ → ℝ}

/-- A bound uniform in the interaction, with no smoothness or independence
required beyond the conditional one-variable interval bounds. -/
theorem smallGap_measure (hA : A.IsHermitian) {K : ℝ} (hK : 0 < K)
    (ha : ∀ m, 1 ≤ K * |a m|) {q : ℝ → ℝ≥0∞}
    (hμ : ∀ m, ConditionalBound μ m q) {δ : ℝ} (hδ : 0 < δ) :
    μ {x | SmallGap (model A a x) δ} ≤
      2 * (8 : ℝ≥0∞) ^ Fintype.card Λ * q (16 * 2 ^ Fintype.card Λ * K * δ) := by
  refine le_trans ((span hK ha).smallGap_measure hA hK hμ hδ) ?_
  simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  have hcard : (Fintype.card (Mask Λ) : ℝ≥0∞) ≤ 2 ^ Fintype.card Λ := by
    exact_mod_cast card_mask_le (Λ := Λ)
  calc
    _ ≤ (2 : ℝ≥0∞) ^ Fintype.card Λ *
        (2 * (2 ^ Fintype.card Λ : ℝ≥0∞) ^ 2 * q (16 * 2 ^ Fintype.card Λ * K * δ)) :=
      mul_le_mul_left hcard _
    _ = _ := by
      rw [show (8 : ℝ≥0∞) = 2 * 2 ^ 2 by norm_num, mul_pow 2 (2 ^ 2 : ℝ≥0∞), pow_right_comm]
      ring

/-- A fixed-strength estimate exponential in the number of spins and
linear in the gap threshold. The amplitude assumption allows exponentially
weak products as the interval grows. -/
theorem limited_attraction (hA : A.IsHermitian) {L : ℝ} (hL : 0 < L)
    (ha : ∀ m, 1 ≤ L ^ Fintype.card Λ * |a m|) {ρ : ℝ≥0∞}
    (hμ : ∀ m, ConditionalBound μ m (fun r => ρ * ENNReal.ofReal r))
    {δ : ℝ} (hδ : 0 < δ) :
    μ {x | SmallGap (model A a x) δ} ≤
      32 * ρ * (16 * ENNReal.ofReal L) ^ Fintype.card Λ * ENNReal.ofReal δ := by
  refine (smallGap_measure hA (by positivity) ha hμ hδ).trans_eq ?_
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * (2 : ℝ) ^ Fintype.card Λ *
    L ^ Fintype.card Λ), ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * (2 : ℝ) ^ Fintype.card Λ),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), ENNReal.ofReal_pow hL.le,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [show (16 : ℝ≥0∞) = 8 * 2 by norm_num, mul_pow, mul_pow]
  ring

/-- For example take the amplitudes to be powers of s, with exponents
given by the lengths of the smallest intervals containing each product.
The single-site and bond amplitudes can be larger. This version uses a
product law and the full eigenvalue list, including multiplicities. -/
theorem eigenvalue_gaps_pi (hA : A.IsHermitian) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    {ℓ : Mask Λ → ℕ} (hℓ : ∀ m, ℓ m ≤ Fintype.card Λ)
    (ha : ∀ m, s ^ ℓ m ≤ |a m|) (ν : Mask Λ → Measure ℝ)
    [∀ m, IsProbabilityMeasure (ν m)] {ρ : ℝ≥0∞} (hν : ∀ m, ν m ≤ ρ • volume)
    {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi ν {x | ∃ i j : Λ → Bool, i ≠ j ∧
      |(hermitian hA a x).eigenvalues i - (hermitian hA a x).eigenvalues j| ≤ δ} ≤
      32 * ρ * (16 * ENNReal.ofReal s⁻¹) ^ Fintype.card Λ * ENNReal.ofReal δ := by
  have hh (m) : 1 ≤ s⁻¹ ^ Fintype.card Λ * |a m| := by
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_of_le_one hs.le hs' (hℓ m)).trans (ha m)
  refine le_trans (measure_mono ?_) (limited_attraction hA (inv_pos.mpr hs) hh
    (fun m => conditionalBound_pi ν (intervalBound_of_dominated (hν m))) hδ)
  rintro x ⟨i, j, hij, hg⟩
  exact smallGap_of_eigenvalues (hermitian hA a x) hij hg

end Mbl.Probability.Walsh
