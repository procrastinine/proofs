module

public import Mbl.Intervals.Bins

/-!
# From joint small-value bounds to a tail for the list test

The finite cover by logarithmic bins gives the same exponential slope
as the half-moment bound. No independence among denominators is used,
and no integration or analytic continuation of a logarithm at zero is
needed. The probability bounds are conditional on the exterior.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open MeasureTheory Finset Mbl.Probability.Front
open scoped Topology

namespace Lists

variable {Ω I X : Type*} [Fintype I] [MeasurableSpace Ω]
    {P : Measure Ω} {σ : X → MeasurableSpace Ω} {J : Set X}
    {D : Set Ω} {G : I → Ω → ℝ} {β L : ℝ}

/-- Joint small-value hypothesis on every sublist, on the event D of
prior success. The cost L is per row, before logarithmic binning. -/
def Joint (σ : X → MeasurableSpace Ω) (P : Measure Ω) (J : Set X)
    (D : Set Ω) (G : I → Ω → ℝ) (β L : ℝ) : Prop :=
  ∀ (s : Finset I) (u : I → ℝ), (∀ i ∈ s, 0 < u i ∧ u i ≤ 1) →
    LocalUpper σ P J (D ∩ ⋂ i ∈ s, {ω | |G i ω| ≤ u i})
      (Real.exp (L * s.card) * ∏ i ∈ s, (u i)^β)

/-- The per-row cost including integer rounding and the bin sum. -/
def overhead (β L : ℝ) := L + β/2 + Real.log ((1 - Real.exp (-(β/2)))⁻¹)

variable [IsFiniteMeasure P]

theorem Joint.bin_bound (h : Joint σ P J D G β L) (hL : 0 ≤ L) (k : I → ℕ) :
    LocalUpper σ P J (D ∩ {ω | box (fun i => G i ω) k})
      (Real.exp (L * Fintype.card I - β * ∑ i, (k i : ℝ))) := by
  classical
  let s := univ.filter (fun i => k i ≠ 0)
  let u (i : I) := Real.exp (-(k i : ℝ))
  have ht := h s u (fun i _ => ⟨Real.exp_pos _,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))⟩)
  refine (ht.restrict ?_).mono ?_
  · intro ω hω
    exact ⟨hω.1,Set.mem_iInter₂.mpr fun i hi => hω.2 i (mem_filter.mp hi).2⟩
  have hp : ∏ i ∈ s, (u i)^β = Real.exp (-(β * ∑ i, (k i : ℝ))) := by
    have hr : ∑ i ∈ s, (k i : ℝ) = ∑ i, (k i : ℝ) :=
      sum_filter_of_ne fun i _ hi h => hi (by simp [h])
    rw [← hr,mul_sum,← sum_neg_distrib,Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    unfold u
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [hp,← Real.exp_add,Real.exp_le_exp]
  have hk : (s.card : ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ s
  linarith [mul_le_mul_of_nonneg_left hk hL]

/-- A list with a very small product has probability exponentially
small in the logarithmic threshold. Only a linear cost in the number
of rows is incurred, with no dependence on the ambient volume. -/
theorem Joint.tail (h : Joint σ P J D G β L) (hL : 0 ≤ L) (hβ : 0 < β) (H : ℝ) :
    LocalUpper σ P J (D ∩ {ω | excess (fun i => G i ω) H})
      (Real.exp (overhead β L * Fintype.card I - β/2 * H)) := by
  classical
  let t := Fintype.piFinset (fun _ : I => Finset.range (⌈H⌉₊+1))
  let s := β/2
  let n := (Fintype.card I : ℝ)
  let a := Real.exp ((L+s)*n-s*H)
  let z (k : I → ℕ) := ∑ i, (k i : ℝ)
  let E (k : I → ℕ) := if H ≤ n + z k then D ∩ {ω | box (fun i => G i ω) k} else ∅
  let p (k : I → ℕ) := a * Real.exp (-s * z k)
  have hs : 0 < s := half_pos hβ
  have he (k : I → ℕ) (_ : k ∈ t) : LocalUpper σ P J (E k) (p k) := by
    unfold E
    split
    next hk =>
      refine (h.bin_bound hL k).mono ?_
      unfold p a
      rw [← Real.exp_add,Real.exp_le_exp]
      have hh := mul_le_mul_of_nonneg_left hk hs.le
      change L * n - β * z k ≤ _
      unfold s at *
      linarith
    next =>
      intro V _
      rw [Set.empty_inter,measureReal_empty]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) measureReal_nonneg
  have hu := LocalUpper.union t p he
  refine (hu.restrict ?_).mono ?_
  · intro ω hω
    obtain ⟨k,hk,hb,hc⟩ := cover hω.2
    refine Set.mem_iUnion₂.mpr ⟨k,hk,?_⟩
    have hh : H ≤ n + z k := hc
    simpa only [E,hh,↓reduceIte] using (show ω ∈ D ∩ {ω | box (fun i => G i ω) k}
      from ⟨hω.1,hb⟩)
  unfold p
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (box_sum (I := I) (⌈H⌉₊+1) hs)
    (Real.exp_pos _).le).trans_eq ?_
  have hz : 0 < (1 - Real.exp (-s))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)))
  rw [show (1 - Real.exp (-s))⁻¹ ^ Fintype.card I =
      Real.exp (n * Real.log ((1 - Real.exp (-s))⁻¹)) by
    unfold n
    rw [Real.exp_nat_mul,Real.exp_log hz],← Real.exp_add]
  unfold overhead n s
  congr 1
  ring

end Lists

end Mbl.Intervals
