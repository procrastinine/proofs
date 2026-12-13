module

public import Mbl.Counting.RarePatternScale
public import Mbl.Counting.RarePatternTail
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Choosing a common field for a clean interval

The marginal may have atoms and need not have a density. A finite
grid gives a deterministic target of sufficient mass for each length.
It is chosen before the sample or the position of the interval.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.RarePattern

open MeasureTheory ProbabilityTheory Finset Filter Real

/-- Fields within l⁻⁴ of a fixed target v. -/
def near (l : ℕ) (v : ℝ) := {x : ℝ | |x-v| ≤ 1/(l:ℝ)^4}

lemma measurable_near (l : ℕ) (v : ℝ) : MeasurableSet (near l v) :=
  measurableSet_le (by fun_prop) measurable_const

variable {W : ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- The support can be any subset of the bounded interval. -/
theorem target (hW : 0 ≤ W) (hs : ρ.real (Set.Icc (-W) W) = 1)
    {l : ℕ} (hl : 0 < l) :
    ∃ v : ℝ, |v| ≤ W ∧ mass W l ≤ ρ.real (near l v) := by
  let a := (l:ℝ)^4
  let k := ⌊2*W*a⌋₊
  let v (j : ℕ) := (j:ℝ)/a - W
  have ha : 0 < a := by unfold a; positivity
  have hk : (k:ℝ) ≤ 2*W*a := Nat.floor_le (by positivity)
  have hv (j : ℕ) (hj : j ∈ range (k+1)) : |v j| ≤ W := by
    have h : (j:ℝ) ≤ 2*W*a := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hj))).trans hk
    unfold v
    rw [abs_le]
    exact ⟨by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) j) ha.le],
      by linarith [(div_le_iff₀ ha).mpr h]⟩
  have hcov : Set.Icc (-W) W ⊆ ⋃ j ∈ range (k+1), near l (v j) := by
    intro x hx
    let j := ⌊(x+W)*a⌋₊
    have h₀ : 0 ≤ (x+W)*a := mul_nonneg (by linarith [hx.1]) ha.le
    have hj : j ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hx.2]) ha.le)
    refine Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr (Nat.lt_succ_iff.mpr hj),?_⟩
    change |x-((j:ℝ)/a - W)| ≤ 1/a
    have he : (j:ℝ)/a ≤ x+W := (div_le_iff₀ ha).mpr (Nat.floor_le h₀)
    have ht : x+W ≤ ((j:ℝ)+1)/a := (le_div_iff₀ ha).mpr (Nat.lt_floor_add_one _).le
    rw [add_div] at ht
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hu : 1 ≤ ∑ j ∈ range (k+1), ρ.real (near l (v j)) :=
    hs.ge.trans ((measureReal_mono hcov (measure_ne_top ρ _)).trans (measureReal_biUnion_finset_le _ _))
  by_contra! h
  have ht := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega : k+1 ≠ 0))
    (fun j hj => h (v j) (hv j hj))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at ht
  refine (not_lt_of_ge (show ((k:ℝ)+1)*mass W l ≤ 1 from ?_)) (hu.trans_lt ht)
  unfold mass
  rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
  change (k:ℝ)+1 ≤ 1+2*W*a
  linarith

/-- One sequence of target fields works simultaneously at every site. -/
theorem targets (hW : 0 ≤ W) (hs : ρ.real (Set.Icc (-W) W) = 1) :
    ∃ v : ℕ → ℝ, (∀ l, |v l| ≤ W) ∧
      ∀ l, 0 < l → mass W l ≤ ρ.real (near l (v l)) := by
  have h (l : ℕ) : ∃ v : ℝ, |v| ≤ W ∧ (0 < l → mass W l ≤ ρ.real (near l v)) := by
    by_cases hl : 0 < l
    · obtain ⟨v,hv,hm⟩ := target hW hs hl
      exact ⟨v,hv,fun _ => hm⟩
    · exact ⟨0,by simpa using hW,fun ht => False.elim (hl ht)⟩
  choose v hv hm using h
  exact ⟨v,hv,hm⟩

end Mbl.Counting.RarePattern
