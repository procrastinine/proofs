module

public import Mbl.Localization.Filtered

/-!
# Cutting spectral filters at the contacts

Classify modes by whether an amplitude on the left contact exceeds a
chosen threshold. A small correlator between the contacts ensures that
every selected mode is small on the right. The corresponding spectral
filter can therefore be adjusted at both contacts at small cost. The
adjustment assigns all terms meeting a contact to the correct side.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

variable {I : Type*} [DecidableEq I] [Fintype I] {H : Matrix I I ℝ}
    {i j : I} {L R : Finset I} {δ M : ℝ}

namespace Modes

variable (U : Modes H)

/-- Uniform control of all eigenfunction correlators across two contacts. -/
def Cross (L R : Finset I) (δ : ℝ) : Prop :=
  ∀ i ∈ L, ∀ j ∈ R, U.overlap i j ≤ δ ^ 2

/-- Keep the energy of a mode only if it reaches the left contact. -/
def select (L : Finset I) (δ : ℝ) (a : I) : ℝ :=
  if ∃ i ∈ L, δ < |U.entry a i| then U.energy a else 0

theorem select_le (hM : 0 ≤ M) (he : ∀ a, |U.energy a| ≤ M) (L : Finset I) (δ : ℝ)
    (a : I) : |U.select L δ a| ≤ M := by
  unfold select
  split
  · exact he a
  · rwa [abs_zero]

theorem filter_error {e f : I → ℝ} (i j : I)
    (h : ∀ a, |e a - f a| * |U.entry a i| ≤ M) :
    |U.filtered e i j - U.filtered f i j| ≤ Fintype.card I * M := by
  simp only [filtered, Matrix.of_apply, ← Finset.sum_sub_distrib, ← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : I, M := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (U.abs_entry_le_one a j) (by positivity)).trans
        ((mul_one _).le.trans (h a))
    _ = _ := by simp

theorem contact_left (he : ∀ a, |U.energy a| ≤ M) (hδ : 0 ≤ δ)
    (hi : i ∈ L) (j : I) :
    |H i j - U.filtered (U.select L δ) i j| ≤ Fintype.card I * (M * δ) := by
  have ht : H i j = U.filtered U.energy i j := by rw [U.resolution]
  rw [ht]
  apply U.filter_error
  intro a
  unfold select
  split
  · have hm := (abs_nonneg _).trans (he a)
    simp [mul_nonneg hm hδ]
  · next h =>
    rw [sub_zero]
    exact mul_le_mul (he a) (le_of_not_gt fun ha => h ⟨i, hi, ha⟩)
      (abs_nonneg _) ((abs_nonneg _).trans (he a))

variable {U}

theorem Cross.contact_right (hc : U.Cross L R δ)
    (he : ∀ a, |U.energy a| ≤ M) (hδ : 0 ≤ δ) (hi : i ∈ R) (j : I) :
    |U.filtered (U.select L δ) i j| ≤ Fintype.card I * (M * δ) := by
  have ht : U.filtered (fun _ => 0) i j = 0 := by simp [filtered]
  rw [← sub_zero (U.filtered _ _ _), ← ht]
  apply U.filter_error
  intro a
  simp only [sub_zero, select]
  split
  · next h =>
    obtain ⟨k, hk, hka⟩ := h
    have hh := (U.term_le_overlap a k i).trans (hc k hk i hi)
    have ha : |U.entry a i| ≤ δ := by
      by_contra! hn
      nlinarith
    exact mul_le_mul (he a) ha (abs_nonneg _) ((abs_nonneg _).trans (he a))
  · have hm := (abs_nonneg _).trans (he a)
    simp [mul_nonneg hm hδ]

end Modes

namespace Bridge

omit [Fintype I] in
/-- Whether an entry of a hopping matrix involves the specified contact. -/
def touches (L : Finset I) (i j : I) : Prop := i ∈ L ∨ j ∈ L

instance (L : Finset I) (i j : I) : Decidable (touches L i j) :=
  inferInstanceAs (Decidable (i ∈ L ∨ j ∈ L))

/-- On the left contact use the physical coefficients, on the right
contact use zero, and in the interior keep the spectral filter. -/
def trim (H P : Matrix I I ℝ) (L R : Finset I) : Matrix I I ℝ :=
  Matrix.of fun i j => if touches L i j then H i j else if touches R i j then 0 else P i j

variable {P : Matrix I I ℝ}

omit [Fintype I] in
theorem trim_hermitian (hh : H.IsHermitian) (hp : P.IsHermitian) (L R : Finset I) :
    (trim H P L R).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have he (S : Finset I) : touches S j i = touches S i j := propext or_comm
  simp only [trim, Matrix.of_apply, star_trivial, he, hh.isSymm.apply i j, hp.isSymm.apply i j]

omit [Fintype I] in
theorem right_zero (H P : Matrix I I ℝ) (R : Finset I) (h : touches L i j) :
    (H - trim H P L R) i j = 0 := by
  simp [trim, h]

omit [Fintype I] in
theorem left_zero (hs : ∀ i j, touches L i j → touches R i j → H i j = 0)
    (P : Matrix I I ℝ) (h : touches R i j) : trim H P L R i j = 0 := by
  by_cases he : touches L i j
  · simp [trim, he, hs i j he h]
  · simp [trim, h, he]

theorem trim_error {U : Modes H} (hh : H.IsHermitian) (hc : U.Cross L R δ)
    (he : ∀ a, |U.energy a| ≤ M) (hδ : 0 ≤ δ) (i j : I) :
    let P := U.filtered (U.select L δ)
    |(trim H P L R - P) i j| ≤ Fintype.card I * (M * δ) := by
  let P := U.filtered (U.select L δ)
  have hp : P.IsHermitian := U.filtered_hermitian _
  change |(trim H P L R - P) i j| ≤ _
  rw [Matrix.sub_apply, trim, Matrix.of_apply]
  split
  · next h =>
    rcases h with hi | hj
    · exact U.contact_left he hδ hi j
    · rw [hh.isSymm.apply j i, hp.isSymm.apply j i]
      exact U.contact_left he hδ hj i
  · split
    · next h =>
      rw [zero_sub, abs_neg]
      rcases h with hi | hj
      · exact hc.contact_right he hδ hi j
      · rw [hp.isSymm.apply j i]
        exact hc.contact_right he hδ hj i
    · have hm : 0 ≤ M := (abs_nonneg _).trans (he i)
      rw [sub_self, abs_zero]
      positivity

end Bridge

end Mbl.Localization
