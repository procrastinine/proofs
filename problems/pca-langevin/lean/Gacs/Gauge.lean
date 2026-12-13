import Gacs.CA

/-!
# The π-gauge lemma

A history of the time-dependent rule "apply `F`, then negate every cell at the steps `t` with
`s t = true`" becomes, after the time-dependent global relabelling
`η'(t, x) = η(t, x) xor g(t)` with `g(t)` the parity of the number of negations before time `t`,
a history of plain `F` with exactly the same violation set. The only property of `F` used is
that it commutes with global negation, which holds for majority of three.

In `±1` language: `s_t ∈ {+1, -1}`, rule `s_t · majority`, gauge `g(t) = ∏_{u<t} s_u`.
-/

namespace Gacs

variable {X : Type*}

/-- `gaugeBit s t` is the parity of the number of `u < t` with `s u = true`. -/
def gaugeBit (s : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | t + 1 => xor (gaugeBit s t) (s t)

/-- The step `F` followed by a global negation at the steps `t` with `s t = true`. -/
def flipStep (s : ℕ → Bool) (F : Step X Bool) : ℕ → Step X Bool :=
  fun t c x => xor (s t) (F c x)

/-- The gauge transformation `η'(t, x) = η(t, x) xor gaugeBit s t`. -/
def gauge (s : ℕ → Bool) (η : History X Bool) : History X Bool :=
  fun t x => xor (η t x) (gaugeBit s t)

/-- A step commutes with global negation of the configuration. -/
def NegEquivariant (F : Step X Bool) : Prop :=
  ∀ (c : X → Bool) (x : X), F (fun y => !c y) x = !F c x

theorem necStep_negEquivariant : NegEquivariant necStep := by
  intro c i
  simp only [necStep, maj_not]

theorem NegEquivariant.xor_const {F : Step X Bool} (hF : NegEquivariant F) (c : X → Bool)
    (b : Bool) (x : X) : F (fun y => xor (c y) b) x = xor (F c x) b := by
  cases b
  · simp
  · simpa using hF c x

/-- The gauge transformation is an involution. -/
theorem gauge_gauge (s : ℕ → Bool) (η : History X Bool) : gauge s (gauge s η) = η := by
  funext t x
  simp [gauge]

/-- **π-gauge lemma.** For a step `F` commuting with global negation, the gauge-transformed
history has the same violation set with respect to plain `F` as the original history has with
respect to "`F` then negate at the steps selected by `s`". -/
theorem violSet_gauge {F : Step X Bool} (hF : NegEquivariant F) (s : ℕ → Bool)
    (η : History X Bool) : violSet F (gauge s η) = violSetT (flipStep s F) η := by
  ext ⟨t, x⟩
  have key : F (gauge s η t) x = xor (F (η t) x) (gaugeBit s t) :=
    hF.xor_const (η t) (gaugeBit s t) x
  simp only [violSet, violSetT, Set.mem_ofPred_eq, flipStep, key]
  simp only [gauge, gaugeBit]
  cases η (t + 1) x <;> cases gaugeBit s t <;> cases s t <;> cases F (η t) x <;> decide

/-- π-gauge lemma for NEC majority. -/
theorem violSet_necStep_gauge (s : ℕ → Bool) (η : History (ℤ × ℤ) Bool) :
    violSet necStep (gauge s η) = violSetT (flipStep s necStep) η :=
  violSet_gauge necStep_negEquivariant s η

/-- Fault-free form: `η` follows "`F` then negate at the steps selected by `s`" exactly iff the
gauge-transformed history is a trajectory of `F`. -/
theorem isTrajectory_gauge_iff {F : Step X Bool} (hF : NegEquivariant F) (s : ℕ → Bool)
    (η : History X Bool) :
    IsTrajectory F (gauge s η) ↔ ∀ t x, η (t + 1) x = flipStep s F t (η t) x := by
  rw [isTrajectory_iff_violSet_eq_empty, violSet_gauge hF]
  constructor
  · intro h t x
    by_contra hne
    have : (t, x) ∈ violSetT (flipStep s F) η := hne
    rw [h] at this
    exact this
  · intro h
    ext ⟨t, x⟩
    simp [mem_violSetT, h t x]

end Gacs
