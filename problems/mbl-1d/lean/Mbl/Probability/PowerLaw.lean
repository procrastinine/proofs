module

public import Mbl.Probability.Concentration
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Repeated one-field concentration with a power law

Suppose a small value of F constrains one field to an interval of radius
r/G, where G depends only on the remaining fields. A power law for G at
zero transfers to F with the same exponent as long as that exponent is
strictly below the one for the field law. Consequently the prefactor
grows at most exponentially in the number of such steps.
-/

@[expose] public section
noncomputable section

open Finset Function MeasureTheory
open scoped ENNReal

namespace Mbl.Probability

/-- A Hölder interval bound with constant ρ and exponent β. -/
def powerLaw (ρ β r : ℝ) := ENNReal.ofReal (ρ * r ^ β)

/-- A bound on the lower tail, stated for every positive threshold. -/
def LowerTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ)
    (s A : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → μ {x | F x ≤ r} ≤ powerLaw A s r

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ}
  {s A C : ℝ}

lemma LowerTail.mono (h : LowerTail μ F s A) (hle : A ≤ C) : LowerTail μ F s C := by
  intro r hr
  exact (h r hr).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr.le _)))

lemma lowerTail_one [IsProbabilityMeasure μ] (hs : 0 ≤ s) :
    LowerTail μ (fun _ => 1) s 1 := by
  intro r hr
  by_cases h : 1 ≤ r
  · apply prob_le_one.trans
    simpa [powerLaw] using ENNReal.ofReal_le_ofReal (Real.one_le_rpow h hs)
  · simp [h]

/-- The geometric ratio in the dyadic sum. -/
def tailRatio (β s : ℝ) := (2 : ℝ) ^ s / 2 ^ β

lemma tailRatio_pos (β s : ℝ) : 0 < tailRatio β s := by unfold tailRatio; positivity

lemma tailRatio_lt_one {β : ℝ} (hs : s < β) : tailRatio β s < 1 := by
  rw [tailRatio, div_lt_one (by positivity)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs

/-- Price of passing the tail bound through one conditional interval. -/
def tailCost (ρ β s : ℝ) :=
  1 + (ρ * (2 : ℝ) ^ β * 2 ^ s) * (1 - tailRatio β s)⁻¹

lemma one_le_tailCost {ρ β : ℝ} (hρ : 0 ≤ ρ) (hs : s < β) :
    1 ≤ tailCost ρ β s := by
  have h := sub_pos.mpr (tailRatio_lt_one hs)
  exact le_add_of_nonneg_right (by positivity)

lemma pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (s : ℝ) :
    (x ^ n) ^ s = (x ^ s) ^ n := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]

private lemma dyadic_identity {ρ β r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 < r) (k : ℕ) :
    powerLaw ρ β (2 / 2 ^ k) * powerLaw A s (2 ^ (k + 1) * r) =
      ENNReal.ofReal ((ρ * 2 ^ β * 2 ^ s) * (A * r ^ s)) * ENNReal.ofReal (tailRatio β s) ^ k := by
  unfold powerLaw
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (tailRatio_pos _ _).le,
    ← ENNReal.ofReal_mul' (pow_nonneg (tailRatio_pos _ _).le _)]
  rw [Real.div_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) hr.le,
    pow_rpow_comm (by norm_num), pow_rpow_comm (by norm_num), tailRatio, div_pow, pow_succ]
  congr 1
  ring

private lemma dyadic_sum {ρ β r : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hr : 0 < r) (hs : s < β) :
    powerLaw A s r + ∑' k : ℕ, powerLaw ρ β (2 / 2 ^ k) * powerLaw A s (2 ^ (k + 1) * r) =
      powerLaw (tailCost ρ β s * A) s r := by
  have hp := sub_pos.mpr (tailRatio_lt_one hs)
  simp_rw [dyadic_identity hρ hr]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (tailRatio_pos _ _).le,
    ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul (by positivity)]
  unfold powerLaw
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold tailCost
  congr 1
  ring

variable {I : Type*} [DecidableEq I] {ν : Measure (I → ℝ)}
  {i : I} {ρ β : ℝ} {G H : (I → ℝ) → ℝ}

/-- Conditional concentration transfers the tail of G to H. The interval
center may depend arbitrarily on the remaining fields and on the threshold.
No measurable choice of centers is needed. -/
theorem ConditionalBound.transfer (hi : ConditionalBound ν i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : s < β) (hA : 0 ≤ A)
    (hG : LowerTail ν G s A) (hmG : Measurable G) (hmH : Measurable H)
    (hfix : ∀ x t, G (update x i t) = G x)
    (hsec : ∀ x r, 0 < r → r < G x → ∃ c : ℝ, ∀ t : ℝ,
      H (update x i t) ≤ r → G x * |t - c| ≤ r) :
    LowerTail ν H s (tailCost ρ β s * A) := by
  intro r hr
  let E := {x | H x ≤ r}
  let T (k : ℕ) := {x | r < G x ∧ 2 ^ k * r ≤ G x ∧ G x ≤ 2 ^ (k + 1) * r}
  have hmE : MeasurableSet E := measurableSet_le hmH measurable_const
  have hmT (k) : MeasurableSet (T k) :=
    (measurableSet_lt measurable_const hmG).inter
      ((measurableSet_le measurable_const hmG).inter (measurableSet_le hmG measurable_const))
  have hb (k : ℕ) : ν (E ∩ T k) ≤
      powerLaw ρ β (2 / 2 ^ k) * powerLaw A s (2 ^ (k + 1) * r) := by
    have ht : ν (T k) ≤ powerLaw A s (2 ^ (k + 1) * r) :=
      (measure_mono (fun x (hx : x ∈ T k) => hx.2.2)).trans (hG _ (by positivity))
    have hstay (x : I → ℝ) (t) (h : update x i t ∈ T k) : x ∈ T k := by
      simpa only [T, Set.mem_ofPred, hfix] using h
    refine le_trans (hi.section_inter hmE (hmT k) hstay ?_) (mul_le_mul_right ht _)
    intro x hx μ' hμ'
    obtain ⟨c, hc⟩ := hsec x r hr hx.1
    let u := 1 / (2 : ℝ) ^ k
    have hu : 0 < u := by unfold u; positivity
    have hsub : update x i ⁻¹' E ⊆ Set.Icc (c - u) (c + u) := by
      intro t ht
      have hh := (mul_le_mul_of_nonneg_right hx.2.1 (abs_nonneg (t - c))).trans (hc t ht)
      have hdist : |t - c| ≤ u := by
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mpr
        apply le_of_mul_le_mul_right _ hr
        linarith
      exact ⟨by linarith [(abs_le.mp hdist).2, (abs_le.mp hdist).1],
        by linarith [(abs_le.mp hdist).2]⟩
    refine (measure_mono hsub).trans ((hμ' _ _ (by linarith)).trans_eq ?_)
    congr 1
    unfold u
    ring
  have hsub : E ⊆ {x | G x ≤ r} ∪ ⋃ k, E ∩ T k := by
    intro x hx
    rcases le_or_gt (G x) r with h | h
    · exact Or.inl h
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hr).mpr h.le)
      (by norm_num : (1 : ℝ) < 2)
    exact Or.inr (Set.mem_iUnion.mpr ⟨k, hx, h, (le_div_iff₀ hr).mp hk, ((div_lt_iff₀ hr).mp hk').le⟩)
  rw [← dyadic_sum hρ hA hr hs]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (hG _ hr) ((measure_iUnion_le _).trans (tsum_le_tsum hb))))

/-- An affine expression in one field, with the coefficient measured by
G, inherits a lower-tail estimate for the absolute value of G. -/
theorem ConditionalBound.transfer_affine (hi : ConditionalBound ν i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : s < β) (hA : 0 ≤ A)
    (hG : LowerTail ν (fun x => |G x|) s A) (hmG : Measurable G) (hmH : Measurable H)
    (hfix : ∀ x t, G (update x i t) = G x)
    (haff : ∀ x, ∃ b, ∀ t, H (update x i t) = b + G x * t) :
    LowerTail ν (fun x => |H x|) s (tailCost ρ β s * A) := by
  refine hi.transfer hρ hs hA hG (continuous_abs.measurable.comp hmG)
    (continuous_abs.measurable.comp hmH) (fun x t => by rw [hfix]) ?_
  intro x r hr hg
  obtain ⟨b, hb⟩ := haff x
  have hn : G x ≠ 0 := abs_pos.mp (hr.trans hg)
  refine ⟨-b / G x, fun t ht => ?_⟩
  rw [hb] at ht
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hn, sub_neg_eq_add, add_comm]
  exact ht

/-- A product with one further truncated field difference. The center
may depend on all the other variables. -/
theorem ConditionalBound.transfer_gap (hi : ConditionalBound ν i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : s < β) (hA : 0 ≤ A)
    (hG : LowerTail ν G s A) (hmG : Measurable G) (hmH : Measurable H)
    (hfix : ∀ x t, G (update x i t) = G x)
    (hgap : ∀ x, ∃ b, ∀ t, H (update x i t) = G x * min 1 |t - b|) :
    LowerTail ν H s (tailCost ρ β s * A) := by
  refine hi.transfer hρ hs hA hG hmG hmH hfix ?_
  intro x r hr hg
  obtain ⟨b, hb⟩ := hgap x
  refine ⟨b, fun t ht => ?_⟩
  rw [hb] at ht
  rcases le_total |t - b| 1 with h | h
  · rwa [min_eq_right h] at ht
  rw [min_eq_left h, mul_one] at ht
  exact (hg.not_ge ht).elim

lemma powerLaw_mono {r t : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hr : 0 ≤ r) (ht : r ≤ t) :
    powerLaw ρ β r ≤ powerLaw ρ β t :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr ht hβ) hρ)

open Filter Topology in
/-- In particular a positive power in the estimate rules out a zero. -/
theorem LowerTail.null_nonpos (h : LowerTail μ F s A) (hs : 0 < s) :
    μ {x | F x ≤ 0} = 0 := by
  have ht : Tendsto (powerLaw A s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (powerLaw A s) := by
      unfold powerLaw
      exact ENNReal.continuous_ofReal.comp (continuous_const.mul
        (Real.continuous_rpow_const hs.le))
    simpa [powerLaw, Real.zero_rpow hs.ne'] using hc.continuousWithinAt
      (s := Set.Ioi 0) (x := 0) |>.tendsto
  apply le_zero_iff.mp
  refine ge_of_tendsto ht ((eventually_mem_nhdsWithin).mono fun r hr => ?_)
  exact (measure_mono fun _ hx => le_trans (show _ ≤ _ from hx) (le_of_lt hr)).trans (h r hr)

end Mbl.Probability
