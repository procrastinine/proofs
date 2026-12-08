import Mathlib

/-!
# Deterministic cellular automata, histories and violation sets

Conventions (fixed for the whole project).

* A *configuration* over a site type `X` with alphabet `S` is a function `X → S`.
* A *history* is `η : ℕ → X → S`, time first: `η t x` is the state of site `x` at time `t`.
  Gács writes `η(x,t)` (long-ca-ms-24.tex, Definition "Deterministic cellular automaton" and
  Section 2.3); Swart–Szabó–Toninelli write `X_t(i)` (SST_revision2.tex eq. `Markov`, line 209).
* A *global step* is a map `(X → S) → (X → S)`. Site `x` at time `t+1` is supposed to carry
  `F (η t) x`.
* An *update* is a pair `p = (t, x) : ℕ × X`, meaning "the computation of `η (t+1) x` from
  `η t`". The update is *violated* if `η (t+1) x ≠ F (η t) x`. In Gács's indexing this is the
  space-time point `(x, t+1)`; in ours the update carries the *input* time `t`, so that every
  `p : ℕ × X` is a genuine update and time `0` needs no special case.
-/

namespace Gacs

variable {X S : Type*}

/-- Space-time history: `η t x` is the state of site `x` at time `t`. -/
abbrev History (X S : Type*) := ℕ → X → S

/-- A global step of a cellular automaton: new configuration from old configuration. -/
abbrev Step (X S : Type*) := (X → S) → X → S

/-- Violation set of a history for a time-dependent step `F t`: the updates `(t, x)` at which
`η (t+1) x` differs from the prescribed value `F t (η t) x`. -/
def violSetT (F : ℕ → Step X S) (η : History X S) : Set (ℕ × X) :=
  {p | η (p.1 + 1) p.2 ≠ F p.1 (η p.1) p.2}

/-- Violation set of a history for a time-independent step. -/
def violSet (F : Step X S) (η : History X S) : Set (ℕ × X) :=
  violSetT (fun _ => F) η

/-- `η` is a (fault-free) trajectory of the deterministic step `F`. -/
def IsTrajectory (F : Step X S) (η : History X S) : Prop :=
  ∀ t x, η (t + 1) x = F (η t) x

theorem mem_violSetT {F : ℕ → Step X S} {η : History X S} {t : ℕ} {x : X} :
    (t, x) ∈ violSetT F η ↔ η (t + 1) x ≠ F t (η t) x := Iff.rfl

theorem mem_violSet {F : Step X S} {η : History X S} {t : ℕ} {x : X} :
    (t, x) ∈ violSet F η ↔ η (t + 1) x ≠ F (η t) x := Iff.rfl

theorem isTrajectory_iff_violSet_eq_empty {F : Step X S} {η : History X S} :
    IsTrajectory F η ↔ violSet F η = ∅ := by
  constructor
  · intro h
    ext ⟨t, x⟩
    simp [mem_violSet, h t x]
  · intro h t x
    by_contra hne
    have : (t, x) ∈ violSet F η := hne
    rw [h] at this
    exact this

/-! ## One-dimensional radius-1 automata -/

/-- Local rule of a radius-1 cellular automaton on `ℤ`: `f l c r` is the new state of a cell
whose left neighbour, own state and right neighbour are `l`, `c`, `r`. Gács's `Tr(r₋₁, r₀, r₁)`
(long-ca-ms-24.tex, Section 2.1; `intr.tex` §2.1 in v1). -/
abbrev Rule (S : Type*) := S → S → S → S

/-- Global step of a radius-1 rule on `ℤ`: Gács's `\ol{Tr}(η, x, t) =
Tr(η(x-1,t), η(x,t), η(x+1,t))`. -/
def Rule.step (f : Rule S) : Step ℤ S :=
  fun c x => f (c (x - 1)) (c x) (c (x + 1))

/-- The fault-free history of a rule from an initial configuration. -/
def detHistory (f : Rule S) (ξ : ℤ → S) : History ℤ S
  | 0 => ξ
  | t + 1 => f.step (detHistory f ξ t)

theorem detHistory_isTrajectory (f : Rule S) (ξ : ℤ → S) :
    IsTrajectory f.step (detHistory f ξ) := fun _ _ => rfl

/-! ## The two-dimensional North-East-Centre majority rule (Toom's rule) -/

/-- Majority of three bits. -/
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- Majority of three commutes with negation. -/
theorem maj_not (a b c : Bool) : maj (!a) (!b) (!c) = !(maj a b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Majority of three is monotone in each argument (`false ≤ true`). -/
theorem maj_mono {a b c a' b' c' : Bool} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    maj a b c ≤ maj a' b' c' := by
  revert ha hb hc
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

/-- NEC (North-East-Centre) majority voting on `ℤ × ℤ`: the new state of site `i = (i₁, i₂)` is
the majority of the states of `i`, `i + (0,1)` and `i + (1,0)`.
Source: SST_revision2.tex eq. `phiNEC` (line 272), `φ^NEC(x) = round([x(0,0)+x(0,1)+x(1,0)]/3)`,
applied at site `i` to the shifted configuration (eq. `Markov`, line 209); Gács v2,
Definition 6.6 "Toom rule" (long-ca-ms-24.tex line 3554), neighbourhood `{(0,0),(0,1),(1,0)}`. -/
def necStep : Step (ℤ × ℤ) Bool :=
  fun c i => maj (c i) (c (i.1, i.2 + 1)) (c (i.1 + 1, i.2))

end Gacs
