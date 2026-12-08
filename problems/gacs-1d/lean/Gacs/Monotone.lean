import Gacs.CA

/-!
# Monotone steps and pointwise domination

For a monotone step `F` on `Bool`-valued configurations (`false ≤ true`) and a set `E` of
updates, `lowHistory F E` starts from all-`true`, applies `F` at the updates outside `E` and
writes `false` at the updates in `E`. Every history that starts all-`true` and follows `F` off
`E` (whatever it does on `E`) dominates `lowHistory F E` pointwise. This is the reduction of
"arbitrary faults" to "faults always write zero". SST_revision2.tex only treats faults that
write zero (the constant map `φ⁰`, eq. `Phip`, line 200); this lemma is what lets a Peierls
bound for that case (Theorem `T:ToomPei`, line 783) apply to arbitrary faults.
-/

namespace Gacs

variable {X : Type*}

/-- NEC majority is monotone. -/
theorem necStep_monotone : Monotone necStep := by
  intro c c' h i
  exact maj_mono (h _) (h _) (h _)

open Classical in
/-- The history that starts all-`true`, follows `F` at updates outside `E` and is `false` at the
updates in `E`. -/
noncomputable def lowHistory (F : Step X Bool) (E : Set (ℕ × X)) : History X Bool
  | 0 => fun _ => true
  | t + 1 => fun x => if (t, x) ∈ E then false else F (lowHistory F E t) x

theorem lowHistory_zero (F : Step X Bool) (E : Set (ℕ × X)) (x : X) :
    lowHistory F E 0 x = true := rfl

theorem lowHistory_succ_of_mem {F : Step X Bool} {E : Set (ℕ × X)} {t : ℕ} {x : X}
    (h : (t, x) ∈ E) : lowHistory F E (t + 1) x = false := by
  simp [lowHistory, h]

theorem lowHistory_succ_of_not_mem {F : Step X Bool} {E : Set (ℕ × X)} {t : ℕ} {x : X}
    (h : (t, x) ∉ E) : lowHistory F E (t + 1) x = F (lowHistory F E t) x := by
  simp [lowHistory, h]

/-- `lowHistory F E` follows `F` off `E`. -/
theorem violSet_lowHistory_subset (F : Step X Bool) (E : Set (ℕ × X)) :
    violSet F (lowHistory F E) ⊆ E := by
  rintro ⟨t, x⟩ hp
  by_contra hE
  exact hp (lowHistory_succ_of_not_mem hE)

/-- **Pointwise domination.** If `F` is monotone, `η` starts all-`true` and the violation set of
`η` is contained in `E`, then `lowHistory F E ≤ η` at every space-time point. -/
theorem lowHistory_le {F : Step X Bool} (hF : Monotone F) {E : Set (ℕ × X)} {η : History X Bool}
    (h0 : ∀ x, η 0 x = true) (hE : violSet F η ⊆ E) (t : ℕ) (x : X) :
    lowHistory F E t x ≤ η t x := by
  induction t generalizing x with
  | zero => simp [lowHistory_zero, h0 x]
  | succ t ih =>
    by_cases hp : (t, x) ∈ E
    · rw [lowHistory_succ_of_mem hp]
      exact Bool.false_le _
    · rw [lowHistory_succ_of_not_mem hp]
      have hη : η (t + 1) x = F (η t) x := by
        by_contra hne
        exact hp (hE hne)
      rw [hη]
      exact hF (fun y => ih y) x

/-- Domination with `E` the violation set of `η` itself. -/
theorem lowHistory_violSet_le {F : Step X Bool} (hF : Monotone F) {η : History X Bool}
    (h0 : ∀ x, η 0 x = true) (t : ℕ) (x : X) :
    lowHistory F (violSet F η) t x ≤ η t x :=
  lowHistory_le hF h0 subset_rfl t x

/-- More faults give a lower history. -/
theorem lowHistory_anti {F : Step X Bool} (hF : Monotone F) {E E' : Set (ℕ × X)} (h : E ⊆ E')
    (t : ℕ) (x : X) : lowHistory F E' t x ≤ lowHistory F E t x :=
  lowHistory_le hF (lowHistory_zero F E) ((violSet_lowHistory_subset F E).trans h) t x

/-- Domination for NEC majority: a history that starts all-`true` is, at every space-time point,
at least the history that follows NEC majority off its violation set and is `false` on it. -/
theorem nec_lowHistory_le {η : History (ℤ × ℤ) Bool} (h0 : ∀ i, η 0 i = true) (t : ℕ)
    (i : ℤ × ℤ) : lowHistory necStep (violSet necStep η) t i ≤ η t i :=
  lowHistory_violSet_le necStep_monotone h0 t i

end Gacs
