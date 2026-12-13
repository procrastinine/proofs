module

public import Mbl.Jacobi.Derivatives
public import Mbl.Probability.Diagonalization

/-!
# Physical gap and derivative tests

A labelled diagonalization transfers the two tests to the original
operator. The gap is tested on arbitrary orthogonal eigenstates. The
derivatives are taken on the eigenvalues in spectral order, and failure
of any one of the required derivatives to exist counts as a bad event.
-/

@[expose] public section
noncomputable section

open Matrix Function Filter
open scoped Topology

namespace Mbl.Jacobi

open Probability

variable {I K : Type*} [DecidableEq I] [Fintype K] [DecidableEq K]
    {H : (I → ℝ) → Matrix K K ℂ} {e : (I → ℝ) → K → ℝ}
    {x : I → ℝ} {w r : ℝ}

/-- Differentiability of the labelled levels along the coordinate lines. -/
def RegularLevels (e : (I → ℝ) → K → ℝ) (x : I → ℝ) : Prop :=
  ∀ a i, DifferentiableAt ℝ (fun t => e (update x i t) a) (x i)

/-- A repeated or close pair, a flat pair, or a missing derivative. -/
def PairTest (e : (I → ℝ) → K → ℝ) (w r : ℝ) (x : I → ℝ) : Prop :=
  ¬ RegularLevels e x ∨ ∃ a b, a ≠ b ∧
    (|e x a - e x b| ≤ w ∨ ∀ i, |fieldDerivative (fun y => e y a - e y b) i x| ≤ r)

/-- The gap clause allows arbitrary pairs of normalized, orthogonal
eigenstates of the physical operator at x, including degenerate pairs. -/
def PhysicalTest (hH : ∀ y, (H y).IsHermitian) (w r : ℝ) (x : I → ℝ) : Prop :=
  SmallGap (H x) w ∨ PairTest (fun y => (hH y).eigenvalues) w r x

omit [Fintype K] [DecidableEq K] in
lemma regularLevels_of_good (h : ¬PairTest e w r x) : RegularLevels e x :=
  not_not.mp fun hh => h (Or.inl hh)

omit [Fintype K] [DecidableEq K] in
lemma injective_of_good (h : ¬PairTest e w r x) (hw : 0 ≤ w) : Injective (e x) := by
  intro a b hab
  by_contra hne
  exact h (Or.inr ⟨a,b,hne,Or.inl (by rwa [hab, sub_self, abs_zero])⟩)

/-- Ordered levels agree with the same permutation of the explicit
levels along every coordinate line through a good point. -/
theorem local_order (hH : ∀ y, HasLevels (H y) (e y))
    (hr : RegularLevels e x) (hs : Injective (e x)) :
    ∃ p : Equiv.Perm K, (hH x).hermitian.eigenvalues = e x ∘ p ∧ ∀ a i,
      (fun t => (hH (update x i t)).hermitian.eigenvalues a) =ᶠ[𝓝 (x i)]
        fun t => e (update x i t) (p a) := by
  obtain ⟨p,hp⟩ := (hH x).permutation
  refine ⟨p,hp,fun a i => ?_⟩
  have he : (hH (update x i (x i))).hermitian.eigenvalues = e (update x i (x i)) ∘ p := by
    rw [update_eq_self]
    exact hp
  have hu : Injective (e (update x i (x i))) := by rwa [update_eq_self]
  have h := HasLevels.locally (fun t => hH (update x i t)) (fun b => (hr b i).continuousAt) hu he
  exact h.mono fun t ht => congrFun ht a

theorem physicalTest_of_pair (hH : ∀ y, HasLevels (H y) (e y)) (hw : 0 ≤ w) :
    PhysicalTest (fun y => (hH y).hermitian) w r x → PairTest e w r x := by
  intro h
  by_contra hgood
  have hr := regularLevels_of_good hgood
  have hs := injective_of_good hgood hw
  obtain ⟨p,hp,he⟩ := local_order hH hr hs
  rcases h with hg | hd | ⟨a,b,hab,hpair⟩
  · obtain ⟨a,b,hab,hg⟩ := (hH x).gap hg
    exact hgood (Or.inr ⟨a,b,hab,Or.inl hg⟩)
  · exact hd (fun a i => (hr (p a) i).congr_of_eventuallyEq (he a i))
  · apply hgood
    refine Or.inr ⟨p a,p b,p.injective.ne hab,hpair.imp ?_ ?_⟩
    · intro hh
      simpa only [hp, Function.comp_apply] using hh
    · intro hh i
      have hd := ((he a i).fun_sub (he b i)).deriv_eq
      exact (congrArg abs hd.symm).le.trans (hh i)

end Mbl.Jacobi
