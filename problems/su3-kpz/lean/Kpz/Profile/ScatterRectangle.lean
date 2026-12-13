import Kpz.Profile.ScatterSpin

/-!
# Uniform errors for the rounded rectangle

The scalar square and the first moment of the rectangular operator
give a squared error of order r/N. Keeping the factor r is useful for
the spectator coordinates, whose tests involve division by the width.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {d ι X : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {N : ℝ} {l : RowLabel}

/-- Physical width divided by the scale. -/
def rounded (N : ℝ) (l : RowLabel) : ℝ := (⌊N * l.r⌋₊ : ℝ) / N

lemma rounded_bounds (hN : 0 < N) (l : RowLabel) :
    0 ≤ rounded N l ∧ rounded N l ≤ l.r ∧ l.r ≤ rounded N l + 1 / N := by
  have hr := l.positive
  unfold rounded
  refine ⟨by positivity, (div_le_iff₀ hN).mpr ?_, ?_⟩
  · rw [mul_comm]
    exact Nat.floor_le (by positivity)
  rw [← add_div, le_div_iff₀ hN, mul_comm]
  exact (Nat.lt_floor_add_one _).le

/-- The data of a single rectangular generator, already divided by N.
Operators on all auxiliary registers may be used here. -/
structure Rectangle (ι d : Type) [Fintype ι] [DecidableEq ι]
    [Fintype d] [DecidableEq d] (N : ℝ) (l : RowLabel) where
  height : ℕ
  height_le : height ≤ Fintype.card d
  Z : Matrix d d (Matrix ι ι ℂ)
  quadratic : TwoPoint Z ((rounded N l + (height : ℝ) / N) / 2)

def rowBound (d : Type) [Fintype d] : ℝ := 2 * (1 + (Fintype.card d : ℝ))

def rowError (d : Type) [Fintype d] (N : ℝ) : ℝ := rowBound d / Real.sqrt N

lemma rowBound_one (d : Type) [Fintype d] : 1 ≤ rowBound d := by
  unfold rowBound
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card d)]

lemma rowError_nonneg (d : Type) [Fintype d] (N : ℝ) : 0 ≤ rowError d N := by
  unfold rowError rowBound
  positivity

lemma rowError_sq (d : Type) [Fintype d] (hN : 0 ≤ N) :
    rowError d N ^ 2 = rowBound d ^ 2 / N := by
  rw [rowError, div_pow, Real.sq_sqrt hN]

private lemma width_error (hN : 0 < N) (hNr : 1 ≤ N * l.r) {a : ℝ}
    (ha : 0 ≤ a) {m : ℝ} (ha' : a ≤ m / N) :
    ((rounded N l + a - l.r) / 2) ^ 2 ≤ (1 + m) ^ 2 * (l.r / N) := by
  obtain ⟨_, ht, ht'⟩ := rounded_bounds hN l
  have h₁ : |(rounded N l + a - l.r) / 2| ≤ (1 + m) / N := by
    rw [abs_le, add_div]
    constructor <;> linarith [show 0 ≤ 1 / N by positivity]
  have h₂ : 1 / N ≤ l.r := (div_le_iff₀ hN).mpr (by rwa [mul_comm])
  calc
    _ ≤ ((1 + m) / N) ^ 2 := (sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) h₁ _)
    _ = (1 + m) ^ 2 * (1 / N / N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₂ hN.le) (sq_nonneg _)

namespace Rectangle

variable (R : Rectangle ι d N l)

lemma radius (hN : 1 ≤ N) (hr : l.r ≤ 1) :
    0 ≤ (rounded N l + (R.height : ℝ) / N) / 2 ∧
      (rounded N l + (R.height : ℝ) / N) / 2 ≤ rowBound d := by
  have h₀ := zero_lt_one.trans_le hN
  obtain ⟨ht, ht', _⟩ := rounded_bounds h₀ l
  have ha : (R.height : ℝ) / N ≤ Fintype.card d :=
    (div_le_self (Nat.cast_nonneg _) hN).trans (Nat.cast_le.mpr R.height_le)
  unfold rowBound
  exact ⟨by positivity, by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card d)]⟩

lemma bounded (hN : 1 ≤ N) (hr : l.r ≤ 1) (i j : d) (D : Matrix ι ι ℂ) :
    hn (R.Z i j * D) ≤ rowBound d * hn D := by
  obtain ⟨ha, hb⟩ := R.radius hN hr
  exact (R.quadratic.entry_bound ha i j D).trans (mul_le_mul_of_nonneg_right hb (hn_nonneg _))

variable [TopologicalSpace X] [MeasurableSpace X] {μ : MeasureTheory.Measure X}
  {C : Coherent ι X μ} {x : X} {P : Plane d}

/-- Input about the coherent packet at x. -/
def moment (C : Coherent ι X μ) (x : X) (P : Plane d) : Prop :=
  C.expectation R.Z x = spinMean (rounded N l) ((R.height : ℝ) / N) P

theorem error_sq (hN : 0 < N) (hNr : 1 ≤ N * l.r) (he : R.moment C x P) (i j : d) :
    hn (R.Z i j * C.proj x - spin l.r P i j • C.proj x) ^ 2 ≤
      rowBound d ^ 2 * (l.r / N) := by
  let m : ℝ := Fintype.card d
  let a := (R.height : ℝ) / N
  have hr := l.positive
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ m / N := div_le_div_of_nonneg_right (Nat.cast_le.mpr R.height_le) hN.le
  have hp : -(1 : ℝ) ≤ (P.val j j).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans (plane_entry_le P j j))).1
  have h₁ := width_error hN hNr ha ha'
  have h₂ : a * l.r * (1 - (P.val j j).re) ≤ 2 * m * (l.r / N) := by
    calc
      _ ≤ a * l.r * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ m / N * l.r * 2 := by gcongr
      _ = _ := by ring
  refine (Finset.single_le_sum
    (f := fun k => hn (R.Z k j * C.proj x - spin l.r P k j • C.proj x) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ?_
  rw [spin_variance R.quadratic he]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change (1 + m) ^ 2 + 2 * m ≤ (2 * (1 + m)) ^ 2
  nlinarith

lemma error (hN : 0 < N) (hNr : 1 ≤ N * l.r) (hr : l.r ≤ 1)
    (he : R.moment C x P) (i j : d) :
    hn (R.Z i j * C.proj x - spin l.r P i j • C.proj x) ≤ rowError d N := by
  apply (pow_le_pow_iff_left₀ (hn_nonneg _) (rowError_nonneg _ _) two_ne_zero).mp
  rw [rowError_sq d hN.le]
  refine (R.error_sq hN hNr he i j).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hr) hN.le

end Rectangle
end Kpz.Profile.Scatter
