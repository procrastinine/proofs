import Kpz.Profile.ScatterCharge

/-!
# Uniform polynomial constants for a list

The same bound controls the endpoint amplitudes, the mean square
approximation, the Lipschitz constant after smoothing and the coupled
displacement at one gate. In particular, the power of the list length
is independent of the number of interchanges.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  {ν : α → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]
  {s : α → RowLabel} {I R L : List α} {T : (α → Plane d) → α → Plane d}
  {K δ : ℝ}

lemma Separated.nodup (h : Separated s I) : I.Nodup :=
  List.Pairwise.imp (fun {_ _} hij he => hij (by rw [he])) h

/-- A common upper bound for the charge amplitudes. -/
def amplitude (m : ℕ) (K : ℝ) := (m : ℝ) * K * K

/-- Translation bound per unit charge, for m labels. -/
def variationRate (d : Type) [Fintype d] (m : ℕ) : ℝ :=
  (Fintype.card d : ℝ) * (64 * (m : ℝ) * (Fintype.card d : ℝ)) * Real.pi

/-- Dimension-dependent constant, uniform in the register and the scales. -/
def comparisonConstant (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] :=
  129 + 8 * coneFactor d + 128 * (Fintype.card d : ℝ) ^ 2 * Real.pi

def comparisonBound (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] (m : ℕ) (K : ℝ) :=
  comparisonConstant d * (1 + (m : ℝ)) ^ 4 * K ^ 5

lemma comparisonConstant_one (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] :
    1 ≤ comparisonConstant d := by
  have hd := one_le_coneFactor d
  have hp : 0 ≤ 128 * (Fintype.card d : ℝ) ^ 2 * Real.pi := by positivity
  unfold comparisonConstant
  linarith

private lemma monomial_le (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] (m : ℕ)
    (hK : 1 ≤ K) {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 5)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ comparisonConstant d) :
    c * (m : ℝ) ^ a * K ^ b ≤ comparisonBound d m K := by
  have h₀ : 0 ≤ K := zero_le_one.trans hK
  have hm : (m : ℝ) ^ a ≤ (1 + (m : ℝ)) ^ 4 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg m) (le_add_of_nonneg_left zero_le_one) a).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg m)) ha)
  unfold comparisonBound
  exact mul_le_mul (mul_le_mul hc' hm (by positivity) (hc.trans hc'))
    (pow_le_pow_right₀ hK hb) (by positivity) (mul_nonneg (hc.trans hc') (by positivity))

lemma comparison_bounds (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] (m : ℕ)
    (hK : 1 ≤ K) :
    let B := comparisonBound d m K
    let W := amplitude m K
    1 ≤ B ∧ W ≤ B ∧ (m : ℝ) ^ 2 * (128 * K ^ 4 * K) ≤ B ∧
      8 * coneFactor d * W ≤ B ∧ 2 * W * (m : ℝ) * (W * variationRate d m) ≤ B := by
  have hd := one_le_coneFactor d
  have hp : 0 ≤ 128 * (Fintype.card d : ℝ) ^ 2 * Real.pi := by positivity
  have h₁ := comparisonConstant_one d
  have h₂ : 128 ≤ comparisonConstant d := by unfold comparisonConstant; linarith
  have h₃ : 8 * coneFactor d ≤ comparisonConstant d := by unfold comparisonConstant; linarith
  have h₄ : 128 * (Fintype.card d : ℝ) ^ 2 * Real.pi ≤ comparisonConstant d := by
    unfold comparisonConstant
    linarith
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using monomial_le d m hK (by decide : 0 ≤ 4) (by decide : 0 ≤ 5) zero_le_one h₁
  · exact le_trans (le_of_eq (by unfold amplitude; ring))
      (monomial_le d m hK (by decide : 1 ≤ 4) (by decide : 2 ≤ 5) zero_le_one h₁)
  · exact le_trans (le_of_eq (by ring))
      (monomial_le d m hK (by decide : 2 ≤ 4) le_rfl (by norm_num) h₂)
  · exact le_trans (le_of_eq (by unfold amplitude; ring))
      (monomial_le d m hK (by decide : 1 ≤ 4) (by decide : 2 ≤ 5) (by linarith) h₃)
  · exact le_trans (le_of_eq (by unfold amplitude variationRate; ring))
      (monomial_le d m hK le_rfl (by decide : 4 ≤ 5) hp h₄)

lemma charge_amplitude {q : Matrix d d ℂ} (hK : 1 ≤ K) (hq : probeWeight q ≤ K)
    (hs : Separated s L) (hw : ∀ k ∈ L, (s k).r ≤ K) :
    chargeWeight s q L ≤ amplitude (Fintype.card α) K := by
  have h₀ := zero_le_one.trans hK
  exact (chargeWeight_bound q hw).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.nodup.length_le_card) h₀)
    hq (probeWeight_nonneg q) (by positivity))

lemma entryRate_le (d : Type) [Fintype d] (hs : Separated s R) :
    entryRate d R ≤ variationRate d (Fintype.card α) := by
  unfold entryRate variationRate
  have h := hs.nodup.length_le_card
  gcongr

theorem charge_approximation (hν : Invariant ν) (hs : Separated s I)
    (ht : Reorders s I R T) (hc : Continuous T)
    (hL : ∀ k ∈ L, k ∈ R) (hl : Separated s L)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) {q : Matrix d d ℂ}
    (hK : 1 ≤ K) (hq : probeWeight q ≤ K) (hw : ∀ k ∈ L, (s k).r ≤ K) :
    Approximable (Measure.pi ν) frameDistance (comparisonBound d (Fintype.card α) K)
      δ (charge s q L ∘ T) := by
  have hf := charge_test hν hs ht hc q hL
  have ha := charge_amplitude hK hq hl hw
  have he := entryRate_le d (hs.perm ht.perm)
  obtain ⟨_, _, _, hb₁, hb₂⟩ := comparison_bounds d (Fintype.card α) hK
  have ha' := hf.weight
  have h₃ := ha'.trans ha
  have h₁ := entryRate_nonneg d R
  have h₂ := zero_le_one.trans (one_le_coneFactor d)
  exact hf.approximable hν hδ hδ' h₁ (le_trans (by gcongr) hb₂) (le_trans (by gcongr) hb₁)

end Kpz.Profile.Scatter
