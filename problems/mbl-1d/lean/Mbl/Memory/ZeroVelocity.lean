module

public import Mbl.Memory.Barrier
public import Mbl.Memory.Runs

/-!
# No propagation across inactive sites at arbitrary strengths

In a nearest-neighbor chain, even one inactive position between two
observables suffices for exact commutation at all times. With exponentially
rare long runs, the probability of any signal across a gap is exponentially
small in its length. The exceptional event is independent of the interactions,
which can have arbitrary strength and complex entries.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

open Ising

namespace ProductSystem

open MeasureTheory Ising.Chain
open scoped ENNReal

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ}
    {σ : I → Type*} {D : Config σ → ℝ} {α : I → Prop}

/-- A one-site change in the diagonal interaction only needs the states
at that site and its immediate neighbors. -/
def Nearest (p : I → ℤ) (D : Config σ → ℝ) : Prop :=
  ∀ i, Influence D {i} (ball p i 1 1)

/-- Operator terms are supported on active sites with diameter at most one. -/
def ActiveTerms {L : Type*} (p : I → ℤ) (α : I → Prop) (R : L → Finset I)
    (F : L → Op σ) : Prop :=
  ∀ l, (F l).IsHermitian ∧ OnSites (R l) (F l) ∧
    (F l ≠ 0 → ∀ i ∈ R l, α i ∧ ∀ j ∈ R l, |p i - p j| ≤ 1)

/-- All sites strictly to the left of a position. -/
def left (p : I → ℤ) (u : ℤ) : Finset I := Finset.univ.filter (fun i => p i < u)

/-- All sites strictly to the right of a position. -/
def right (p : I → ℤ) (u : ℤ) : Finset I := Finset.univ.filter (fun i => u < p i)

omit [DecidableEq I] in
@[simp] theorem mem_left {i : I} {u : ℤ} : i ∈ left p u ↔ p i < u := by simp [left]

omit [DecidableEq I] in
@[simp] theorem mem_right {i : I} {u : ℤ} : i ∈ right p u ↔ u < p i := by simp [right]

omit [DecidableEq I] in
theorem ActiveTerms.sides {L : Type*} {R : L → Finset I} {F : L → Op σ} {u : ℤ}
    (h : ActiveTerms p α R F) (hu : Vacancy p α u) (l : L) (hl : F l ≠ 0) :
    OnSites (left p u) (F l) ∨ OnSites (right p u) (F l) := by
  have hf := (h l).2.2 hl
  by_cases he : ∃ i ∈ R l, p i < u
  · obtain ⟨i, hi, hip⟩ := he
    left
    apply (h l).2.1.mono
    intro j hj
    rw [mem_left]
    have hne : p j ≠ u := fun heq => hu j heq (hf j hj).1
    have hd := abs_le.mp ((hf i hi).2 j hj)
    omega
  · right
    apply (h l).2.1.mono
    intro i hi
    rw [mem_right]
    have hne : p i ≠ u := fun heq => hu i heq (hf i hi).1
    exact lt_of_le_of_ne (le_of_not_gt fun hlt => he ⟨i, hi, hlt⟩) hne.symm

variable [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)] [∀ i, Nonempty (σ i)]

/-- A single vacancy suffices for arbitrary quantum terms on the two
active sides and arbitrary nearest-neighbor diagonal interactions. -/
theorem vacancy_commute {L : Type*} [Fintype L] {R : L → Finset I} {F : L → Op σ}
    {u : ℤ} {X Y : Op σ} (hd : Nearest p D) (hf : ActiveTerms p α R F)
    (hu : Vacancy p α u) (hx : OnSites (left p u) X) (hy : OnSites (right p u) Y) (t : ℝ) :
    Commute (orbit (realDiag D + ∑ l, F l) X t) Y := by
  let U := Finset.univ.filter fun i => p i ≤ u
  have h₁ : left p u ⊆ U := fun _ hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_left.mp hi).le⟩
  have h₂ : Disjoint U (right p u) := Finset.disjoint_left.mpr fun _ hi hj =>
    (mem_right.mp hj).not_ge (Finset.mem_filter.mp hi).2
  have h₃ : Influence D (left p u) U := by
    refine influence_of_sites fun i hi => (hd i).enlarge ?_
    intro k hk
    have hk' : |p k - p i| ≤ 1 := by simpa using mem_ball.mp hk
    have he := abs_le.mp hk'
    have hl := mem_left.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  exact barrier_terms h₃ h₁ h₂ (fun l => (hf l).1) (hf.sides hu) hx hy t

/-- Absence of a signal between the two indicated half-lines at all
times and for every interaction compatible with the activity pattern. -/
def NoSignal (σ : I → Type*) [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    (p : I → ℤ) (α : I → Prop) (a : ℤ) (n : ℕ) : Prop :=
  ∀ (D : Config σ → ℝ), Nearest p D →
    ∀ (L : Type*) [Fintype L] (R : L → Finset I) (F : L → Op σ),
      ActiveTerms p α R F → ∀ (X Y : Op σ),
        OnSites (left p (a + 1)) X → OnSites (right p (a + n)) Y →
          ∀ t : ℝ, Commute (orbit (realDiag D + ∑ l, F l) X t) Y

theorem noSignal_of_vacancy {a u : ℤ} {n : ℕ} (hl : a < u) (hr : u ≤ a + n)
    (hu : Vacancy p α u) : NoSignal σ p α a n := by
  intro D hd L _ R F hf X Y hx hy t
  refine vacancy_commute hd hf hu (hx.mono ?_) (hy.mono ?_) t
  · intro i hi
    have he := mem_left.mp hi
    rw [mem_left]
    omega
  · intro i hi
    exact mem_right.mpr (hr.trans_lt (mem_right.mp hi))

/-- Zero-velocity bound for arbitrary finite-dimensional site alphabets.
The probability that *any* admissible Hamiltonian gives a nonzero
commutator across `n` intervening positions is at most `b^n`. -/
theorem zero_velocity (σ : I → Type*) [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    [∀ i, Nonempty (σ i)] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → I → Prop} {b : ℝ≥0∞}
    (hp : Function.Injective p) (h : RunBound μ A b) (a : ℤ) (n : ℕ) :
    μ {ω | ¬ NoSignal σ p (A ω) a n} ≤ b ^ n := by
  let u : Fin n → ℤ := fun k => a + (k.val + 1 : ℤ)
  have hu : Function.Injective u := by intro x y he; unfold u at he; omega
  refine (measure_mono ?_).trans (h.no_vacancy hp hu)
  rintro ω hω ⟨k, hk⟩
  exact hω (noSignal_of_vacancy (by unfold u; omega) (by unfold u; omega) hk)

section IsingSpins

omit [DecidableEq I] in
theorem onSites_siteZ (i : I) :
    OnSites {i} (siteZ i : Op (fun _ : I => Bool)) := by
  refine onSites_diagonal (D := spin i) ?_
  intro x y h
  simp only [spin, h i (Finset.mem_singleton_self _)]

theorem onSites_siteX (i : I) :
    OnSites {i} (siteX i : Op (fun _ : I => Bool)) where
  support x y he := by
    have hxy : flip i x = y := by
      by_contra h
      exact he (by simp [siteX, h])
    intro j hj
    rw [← hxy, flip_other (by simpa using hj)]
  fixed g hg x y := by
    have hf : flip i (relabel g x) = relabel g (flip i x) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [relabel, hg i (Finset.mem_singleton_self _)]
      · simp only [flip_other hk, relabel]
    have he : relabel g (flip i x) = relabel g y ↔ flip i x = y :=
      (Equiv.piCongrRight g).injective.eq_iff
    simp [siteX, hf, he]

theorem active_field {V : I → ℝ} (hv : ∀ i, V i ≠ 0 → α i) :
    ActiveTerms p α (fun i => {i}) (fun i => (V i : ℂ) • siteX i) := by
  intro i
  refine ⟨(siteX_hermitian i).smul (by simp [IsSelfAdjoint]), (onSites_siteX i).smul _, ?_⟩
  intro hn j hj
  obtain rfl := Finset.mem_singleton.mp hj
  have he : V j ≠ 0 := fun h => hn (by simp [h])
  exact ⟨hv j he, fun k hk => by simp [Finset.mem_singleton.mp hk]⟩

/-- Explicit transverse-field Ising instance of the all-strength
zero-velocity bound. The observables may extend over entire half-lines. -/
theorem ising_zero_velocity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → I → Prop} {b : ℝ≥0∞}
    (hp : Function.Injective p) (h : RunBound μ A b) (a : ℤ) (n : ℕ) :
    μ {ω | ∃ (D : Bits I → ℝ) (V : I → ℝ) (X Y : Op (fun _ : I => Bool)) (t : ℝ),
      FiniteRange p 1 D ∧ (∀ i, V i ≠ 0 → A ω i) ∧
      OnSites (left p (a + 1)) X ∧ OnSites (right p (a + n)) Y ∧
      ¬ Commute (orbit (hamiltonian D V) X t) Y} ≤ b ^ n := by
  refine (measure_mono ?_).trans (zero_velocity (fun _ : I => Bool) hp h a n)
  rintro ω ⟨D, V, X, Y, t, hd, hv, hx, hy, he⟩ hno
  have hn : Nearest p D := fun i =>
    (hd i 0).restrict (Finset.singleton_subset_iff.mpr (center _ _ _))
  exact he (hno D hn I _ _ (active_field hv) X Y hx hy t)

end IsingSpins

end ProductSystem
end Mbl.Memory
