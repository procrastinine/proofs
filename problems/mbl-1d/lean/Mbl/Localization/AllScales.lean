module

public import Mbl.Localization.JointSign
public import Mbl.Localization.SectorMemory

/-!
# A single exceptional set for all radii and frozen configurations

At a radius 2n, the test against the deleted spectrum involves only
labels within distance 2n plus the interaction range. Counting their
possible values costs a geometric factor in n. A second geometric
factor from the field concentration pays for this and for the size of
the deleted matrix, so the remaining probabilities are summable.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset MeasureTheory Mbl.Probability
open scoped ENNReal

namespace Sector

variable {I α : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ} {K R n : ℕ}
    {F : (I → α) → Matrix I I ℝ} {ρ β s t M q : ℝ}
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- Geometric rate for the loss at successive deleted-spectrum tests. -/
def minorRate (K : ℕ) (β q : ℝ) : ℝ := 4 * K * q ^ β

/-- Exponential upper bound on the number of possible deleted levels. -/
theorem minor_card (hp : Function.Injective p) (i : I) (n : ℕ) :
    ((window (distance p i) (2 * n)).erase i).card ≤ 4 ^ (n + 1) := by
  refine Finset.card_erase_le.trans ((window_card hp i _).trans ?_)
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ _ (n + 1)]
    omega

theorem minor_cost {Ω : Type*} {T : Finset Ω} {m : ℕ} (hq : 0 < q)
    (hc : T.card ≤ K ^ (n + 1)) (hm : m ≤ 4 ^ (n + 1)) (β : ℝ) :
    (∑ _ ∈ T, (m : ℝ≥0∞) * powerLaw ρ β (16 * (2 * q ^ (n + 1)))) ≤
      ENNReal.ofReal ((ρ * 32 ^ β) * minorRate K β q ^ (n + 1)) := by
  have hh : T.card * m ≤ (4 * K) ^ (n + 1) := by
    rw [mul_pow, mul_comm]
    exact Nat.mul_le_mul hm hc
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  refine (mul_le_mul_left (show ((T.card * m : ℕ) : ℝ≥0∞) ≤ ↑((4 * K) ^ (n + 1) : ℕ)
    from Nat.cast_le.mpr hh) _).trans_eq ?_
  rw [powerLaw, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [show 16 * (2 * q ^ (n + 1)) = 32 * q ^ (n + 1) by ring,
    Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hq.le,
    mul_comm ((n + 1 : ℕ) : ℝ), Real.rpow_mul_natCast hq.le]
  unfold minorRate
  ring

variable [Fintype α] [Nonempty α]

/-- At a fixed scale only one conditional interval bound is used, even
though the test is imposed simultaneously on every background. -/
theorem minor_failure (hf : LocalBackground p F R) (hp : Function.Injective p)
    (hA : ∀ τ, (F τ).IsHermitian) (i : I)
    (hμ : ConditionalBound μ i (powerLaw ρ β)) (hq : 0 < q) (n : ℕ) :
    μ {x | ∃ τ, NearMinor (F τ) (window (distance p i) (2 * n)) i (2 * q ^ (n + 1)) x} ≤
      ENNReal.ofReal ((ρ * 32 ^ β) * minorRate (patternCost α R) β q ^ (n + 1)) := by
  obtain ⟨T, hc, ht⟩ := trim_cover (α := α) hp i R n
  let E := fun τ => {x | NearMinor (F τ) (window (distance p i) (2 * n)) i (2 * q ^ (n + 1)) x}
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le T E).trans ?_)
  · rintro x ⟨τ, he⟩
    exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr
      ⟨ht τ, he.transfer (trim_same hf i n τ)⟩⟩
  · refine (Finset.sum_le_sum fun τ _ => ?_).trans (minor_cost (ρ := ρ) hq hc (minor_card hp i n) β)
    exact nearMinor_measure (hA τ) (by simp) hμ (by positivity)

/-- All scales and all sectors, uniformly in the volume. -/
theorem separation_failure (hf : LocalBackground p F R) (hp : Function.Injective p)
    (hA : ∀ τ, (F τ).IsHermitian) (i : I)
    (hμ : ConditionalBound μ i (powerLaw ρ β)) (hρ : 0 ≤ ρ) (hq : 0 < q)
    (hb : minorRate (patternCost α R) β q < 1) :
    let a := minorRate (patternCost α R) β q
    μ {x | ¬ Separated p F x i q} ≤ ENNReal.ofReal (ρ * 32 ^ β * a / (1 - a)) := by
  let a := minorRate (patternCost α R) β q
  have ha : 0 ≤ a := by unfold a minorRate; positivity
  let E := fun n : ℕ => {x | ∃ τ, NearMinor (F τ) (window (distance p i) (2 * n)) i
    (2 * q ^ (n + 1)) x}
  have hs : HasSum (fun n : ℕ => (ρ * 32 ^ β) * a ^ (n + 1)) (ρ * 32 ^ β * a / (1 - a)) := by
    simpa only [pow_succ', ← mul_assoc, div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one ha hb).mul_left (ρ * 32 ^ β * a)
  refine (measure_mono ?_).trans ((measure_iUnion_le E).trans ?_)
  · intro x hx
    by_contra hn
    exact hx fun n τ he => hn (Set.mem_iUnion.mpr ⟨n, τ, he⟩)
  · refine (tsum_le_tsum fun n => minor_failure hf hp hA i hμ hq n).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq]

end Sector

end Mbl.Localization
