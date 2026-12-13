module

public import Mbl.Localization.AllScales

/-!
# Exponential physical localization with mobile and conserved spins

Every site may carry both a mobile spin and a finite conserved label.
An arbitrary interaction among the labels is allowed, and the onsite
potentials and exchange amplitudes may depend on nearby labels.
The following bounds control one common family of commuting signs in
the full physical tensor product, at a hopping strength independent of
the volume. They apply simultaneously to all columns of the selected
many-body eigenbasis and all field-dependent shifts of sector energies.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix MeasureTheory Mbl.Memory Mbl.Memory.Ising Mbl.Probability
open scoped ENNReal Matrix.Norms.L2Operator

namespace Sector

variable {I α : Type*} [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α] [Nonempty α]
    {p : I → ℤ} {F : (I → α) → Matrix I I ℝ} {Q : Operator I (I → α)}
    {i : I} {K R : ℕ} {M ρ β s t d q : ℝ}
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- Explicit exceptional probability. The two terms come from the
correlator bound and from stability at all radii, respectively. -/
def exceptional (K : ℕ) (ρ β s t q : ℝ) : ℝ :=
  let b := K * failureRate ρ β s t
  let a := minorRate K β q
  4 * b / (1 - b) + ρ * 32 ^ β * a / (1 - a)

/-- Physical and sectorwise localization for the same signed occupation
and the same unitary eigenbasis. -/
structure Physical (hp : Function.Injective p) (ha : ∀ τ, PathMatrix p (F τ))
    (hA : ∀ τ, (F τ).IsHermitian) (x : I → ℝ) (R : ℕ) (i : I) (d q : ℝ) : Prop where
  modes : Localized hp ha hA x i d
  physical : JointSign p R i (integral hp hA x i) d q

/-- At any fixed mobile site the failure probability is uniform in the
volume, all allowed interactions and the number of conserved sectors.
A single family of signed occupations is used, with no change of basis
between centers or approximation radii. -/
theorem physical_localization (hf : LocalBackground p F R)
    (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : ∀ τ, PathMatrix p (F τ))
    (hA : ∀ τ, (F τ).IsHermitian)
    (ht : 0 < t) (ht' : t ≤ 1) (h : ∀ τ, Hopping (F τ) (t ^ 2))
    (hq : 0 < q) (hq' : q ≤ 1 / 64) (hdq : decayRate M t ≤ q ^ 2)
    (hb : patternCost α R * failureRate ρ β s t < 1)
    (ha' : minorRate (patternCost α R) β q < 1)
    (hm : ∀ᵐ x ∂μ, ∀ τ, DiagonalBound (F τ) x M) (i : I) :
    μ {x | ¬ Physical hp ha hA x R i (decayRate M t) q} ≤
      ENNReal.ofReal (exceptional (patternCost α R) ρ β s t q) := by
  let K := patternCost α R
  let a := minorRate K β q
  let b := K * failureRate ρ β s t
  have ha0 : 0 ≤ a := by unfold a minorRate; positivity
  have hb0 : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (failureRate_nonneg _ _ _ ht.le)
  have he := (hf.patterns hp).anderson hμ hρ hs hsβ hp ha ht ht' h hb hm i
  have hn := separation_failure hf hp hA i (hμ i) hρ hq ha'
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add he hn).trans_eq ?_))
  · intro x hx
    by_contra hbad
    have hl (τ : I → α) : LocalizedAt p i (modeBasis (hA τ) x) (decayRate M t) :=
      by_contra fun hh => hbad (Or.inl ⟨τ, modeBasis (hA τ) x, hh⟩)
    have hs' : Separated p F x i q := by_contra fun hh => hbad (Or.inr hh)
    have hd : 0 ≤ decayRate M t := decayRate_nonneg _ ht.le
    have hd' : decayRate M t < 1 / 17 := by linarith [small_decay hq hq' hdq]
    exact hx ⟨localized_of_modes hp ha hA x hl hd hd',
      joint_sign hp hf hA h (pow_le_one₀ ht.le ht') hd hq hq' hdq hl hs'⟩
  · have hb' : 0 < 1 - b := sub_pos.mpr hb
    have ha'' : 0 < 1 - a := sub_pos.mpr ha'
    exact (ENNReal.ofReal_add (show 0 ≤ 4 * b / (1 - b) by positivity)
      (show 0 ≤ ρ * 32 ^ β * a / (1 - a) by positivity)).symm

theorem jointError_le (hd : 0 ≤ d) (hq : 0 < q) (hq' : q ≤ 1 / 64)
    (hdq : d ≤ q ^ 2) (n : ℕ) : jointError d q n ≤ 32768 * (2 * q) ^ (n + 1) := by
  have hd' := small_decay hq hq' hdq
  have h₁ : d ≤ q := by nlinarith
  have h₂ := pow_le_pow_left₀ hd h₁ (n + 1)
  have h₃ : Spin.tailError d n ≤ 256 * q ^ (n + 1) := by
    rw [Spin.tailError, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ q ^ (n + 1) by positivity)
      (show 0 ≤ 1 / 2 - d by linarith)]
  have hc : 136 * (n : ℝ) + 37 ≤ 128 * (2 : ℝ) ^ (n + 1) := by
    have hcn : 136 * n + 37 ≤ 128 * 2 ^ (n + 1) := by
      rw [pow_succ]
      have hp := Nat.lt_two_pow_self (n := n)
      omega
    exact_mod_cast hcn
  rw [jointError, Spin.boundaryError, mul_pow]
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ q ^ (n + 1) by positivity)]

omit [Nonempty α] in
/-- The physical truncations converge exponentially fast in operator norm. -/
theorem JointSign.exponential (h : JointSign p R i Q d q)
    (hd : 0 ≤ d) (hq : 0 < q) (hq' : q ≤ 1 / 64) (hdq : d ≤ q ^ 2) (n : ℕ) :
    ∃ Y : Operator I (I → α), JointOn (window (distance p i) (2 * n + R)) Y ∧
      Y.IsHermitian ∧ Y * Y = 1 ∧ trace Y = 0 ∧ ‖Q - Y‖ ≤ 32768 * (2 * q) ^ (n + 1) := by
  obtain ⟨Y, hy, hw, hs, ht, he⟩ := h n
  exact ⟨Y, hy, hw, hs, ht, he.trans (jointError_le hd hq hq' hdq n)⟩

end Sector

end Mbl.Localization
