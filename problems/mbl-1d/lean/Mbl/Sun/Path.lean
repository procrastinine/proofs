module

public import Mbl.Sun.History

/-!
# Finite chains with an arbitrary sequence of coupling strengths

At step zero a new spin is coupled to an unrestricted Hermitian bath.
Each subsequent step adds another spin whose field is independent of
the past and whose spin-reversing interaction can depend on that past.
The integer n counts additions after the spin that we follow.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

/-- A physical growth rule. B j is an upper bound for the mean squared
Hilbert–Schmidt coupling at step j. N bounds the initial bath dimension.
No spacing, eigenvector or conservation condition occurs in this rule. -/
inductive Path (N ρ : ℝ) (B : ℕ → ℝ) :
    ℕ → {Ω ι : Type} → [MeasurableSpace Ω] → [Fintype ι] → [DecidableEq ι] →
    [Nonempty ι] → (μ : Measure Ω) → [IsProbabilityMeasure μ] → History Ω ι → Prop
  | first {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {H : Matrix ι ι ℂ} {V : Matrix (ι × Bool) (ι × Bool) ℂ}
      {ν : Measure ℝ} [IsProbabilityMeasure ν]
      (hH : H.IsHermitian) (hV : Reverses V)
      (hν : BoundedDensity ν ρ) (hN : (Fintype.card ι : ℝ) ≤ N)
      (hb : hsSq V ≤ B 0) :
      Path N ρ B 0 ν (History.first hH hV)
  | restart {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {μ : Measure Ω} [IsProbabilityMeasure μ] (F : History Ω ι)
      {W : Ω → Matrix (ι × Bool) (ι × Bool) ℂ}
      {ν : Measure ℝ} [IsProbabilityMeasure ν]
      (hm : StronglyMeasurable W) (hW : ∀ x, Reverses (W x))
      (hν : BoundedDensity ν ρ) (hN : (Fintype.card ι : ℝ) ≤ N)
      (hi : Integrable (fun x => hsSq (W x)) μ)
      (hb : (∫ x, hsSq (W x) ∂μ) ≤ B 0) :
      Path N ρ B 0 (μ.prod ν) (F.restart hm hW)
  | more {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {F : History Ω ι}
      {W : Ω → Matrix (ι × Bool) (ι × Bool) ℂ}
      {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ}
      (prev : Path N ρ B n μ F)
      (hm : StronglyMeasurable W) (hW : ∀ x, Reverses (W x))
      (hν : BoundedDensity ν ρ)
      (hi : Integrable (fun x => hsSq (W x)) μ)
      (hb : (∫ x, hsSq (W x) ∂μ) ≤ B (n + 1)) :
      Path N ρ B (n + 1) (μ.prod ν) (F.append hm hW)

namespace Path

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {F : History Ω ι}
variable {N ρ : ℝ} {B : ℕ → ℝ} {n : ℕ}

theorem dimension (p : Path N ρ B n μ F) : (Fintype.card ι : ℝ) ≤ N * 2 ^ (n+1) := by
  induction p with
  | first _ _ _ hN _ | restart _ _ _ _ hN _ _ =>
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, pow_one]
    exact mul_le_mul_of_nonneg_right hN (by norm_num)
  | more _ _ _ _ _ _ ih =>
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
      pow_succ _ (_ + 1), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (by norm_num)

/-- Cost at the indicated step before assigning a telescoping weight. -/
def rate (N ρ : ℝ) (B w : ℕ → ℝ) (j : ℕ) : ℝ :=
  4 * Real.pi * ρ / w j * B j + 4 * (N * 2 ^ (j + 1)) * (ρ * w j)

private lemma price_le {ι : Type} [Fintype ι] {j : ℕ} {w : ℕ → ℝ}
    {V : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hρ : 0 ≤ ρ) (hw : 0 < w j) (hb : hsSq V ≤ B j)
    (hd : (Fintype.card (ι × Bool) : ℝ) ≤ N * 2 ^ (j + 1)) :
    price ρ (w j) V ≤ rate N ρ B w j := by
  unfold price rate
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity))


variable {w v : ℕ → ℝ}

private theorem more_tracked
    {W : Ω → Matrix (ι × Bool) (ι × Bool) ℂ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (prev : Path N ρ B n μ F)
    (hm : StronglyMeasurable W) (hW : ∀ x, Reverses (W x))
    (hν : BoundedDensity ν ρ)
    (hi : Integrable (fun x => hsSq (W x)) μ)
    (hb : (∫ x, hsSq (W x) ∂μ) ≤ B (n + 1))
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j) (hv : ∀ j, 0 < v j)
    {c m : ℝ} (ht : F.Tracked μ (w n) c m) :
    (F.append hm hW).Tracked (μ.prod ν) (w (n+1)) (c + v (n+1))
      (m + rate N ρ B w (n+1) / v (n+1)) := by
  have hd := (prev.more hm hW hν hi hb).dimension
  have hr := hν.1
  have hw' := hw (n+1)
  apply ht.append_average hm hW hν hw' (hl n) (hv (n+1))
    (p := fun x => price ρ (w (n+1)) (W x))
  · unfold price
    exact (hi.const_mul _).add (integrable_const _)
  · unfold price rate
    rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity))
  · exact fun _ => le_rfl

theorem tracked (p : Path N ρ B n μ F)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j) (hv : ∀ j, 0 < v j) :
    F.Tracked μ (w n) (∑ j ∈ Finset.range (n+1), v j)
      (∑ j ∈ Finset.range (n+1), rate N ρ B w j / v j) := by
  induction p with
  | first hH hV hν hN hb =>
    simp only [Nat.zero_add, Finset.sum_range_one]
    exact History.first_tracked hH hV hν (hw 0) (hv 0)
      (price_le hν.1 (hw 0) hb (Path.first hH hV hν hN hb).dimension)
  | restart F hm hW hν hN hi hb =>
    simp only [Nat.zero_add, Finset.sum_range_one]
    refine F.restart_average hm hW hν (hw 0) (hv 0) ?_ ?_
    · exact (hi.const_mul _).add (integrable_const _)
    have hd := (Path.restart F hm hW hν hN hi hb).dimension
    have hr := hν.1
    have hw' := hw 0
    unfold price rate
    rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity))
  | more prev hm hW hν hi hb ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => rate N ρ B w j / v j)]
    exact more_tracked prev hm hW hν hi hb hw hl hv ih

/-- A sum of single-step costs bounds the expected supremum over all
times and all volumes up through step n. The resolutions need only be
nonincreasing. The positive weights are arbitrary. -/
theorem memory (p : Path N ρ B n μ F)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j) (hv : ∀ j, 0 < v j) :
    (∫ x, F.peak x ∂μ) ≤ 2 * ((∑ j ∈ Finset.range (n+1), v j) *
      (∑ j ∈ Finset.range (n+1), rate N ρ B w j / v j)) :=
  (p.tracked hw hl hv).bound

end Path

end Mbl.Sun
