module

public import Quench.Local.PopulationLie

/-!
# Controlling an arbitrary connected graph of spin transitions

A corner of a Hamiltonian block is selected by two population
commutators and a third one to separate the orientations. Connectivity
then recovers all off-diagonal units.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.LocalQuench

open Matrix
namespace Control

variable {C A B : Type*} [Fintype C] [DecidableEq C]
    [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    {H : Blocks C A} {K : Blocks C B} {a a' : A} {b b' : B} {i j k : C}

/-- One transition that is identical and independent of the bath. -/
def Edge (H : Blocks C A) (K : Blocks C B) (i j : C) : Prop :=
  i ≠ j ∧ ∃ z : ℂ, z ≠ 0 ∧ H i j = z • (1 : A) ∧ K i j = z • (1 : B)

def Connected (H : Blocks C A) (K : Blocks C B) : Prop :=
  ∀ i j, Relation.ReflTransGen (Edge H K) i j

/-- A particular environment operator available on any off-diagonal unit. -/
def Access (H : Blocks C A) (K : Blocks C B) (a : A) (b : B) : Prop :=
  ∀ i j, i ≠ j → Visible H K (single i j a) (single i j b)

omit [Algebra ℂ A] in
theorem marked_entry (H : Blocks C A) (h : i ≠ j) :
    comm H (P j) i j = H i j := by
  simp [comm, P, single_mul_apply_of_ne _ _ _ _ _ h]

theorem Edge.visible (h : Edge H K i j) :
    Visible H K (single i j 1) (single i j 1) := by
  obtain ⟨hij, z, hz, hh, hk⟩ := h
  have hv := (Visible.mark (H := H) (K := K) j).free.isolate hij
  rw [marked_entry H hij, marked_entry K hij, hh, hk, ← Matrix.smul_single,
    ← Matrix.smul_single] at hv
  exact Visible.scale_back hz hv

theorem Visible.chain (h : Visible H K (single i j a) (single i j b))
    (h' : Visible H K (single j k a') (single j k b')) (hne : i ≠ k) :
    Visible H K (single i k (a * a')) (single i k (b * b')) := by
  simpa only [comm, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hne.symm, sub_zero] using h.bracket h'

theorem Visible.balance (h : Visible H K (single i j a) (single i j b))
    (h' : Visible H K (single j i 1) (single j i 1)) :
    Visible H K (single i i a - single j j a) (single i i b - single j j b) := by
  simpa only [comm, single_mul_single_same, one_mul, mul_one] using h.bracket h'

theorem Visible.reverse (h : Visible H K (single i j a) (single i j b))
    (h' : Visible H K (single j i 1) (single j i 1)) (hne : i ≠ j) :
    Visible H K (single j i a) (single j i b) := by
  have hz := h'.bracket (h.balance h')
  apply Visible.scale_back (z := 2) (by norm_num)
  simp only [comm, mul_sub, sub_mul, single_mul_single_same, one_mul, mul_one,
    single_mul_single_of_ne _ _ _ _ hne,
    sub_zero, zero_sub, sub_neg_eq_add] at hz
  simpa only [two_smul] using hz

theorem Connected.units (h : Connected H K) : Access H K 1 1 := by
  intro i j hij
  have hp := h i j
  induction hp with
  | refl => exact (hij rfl).elim
  | @tail t k _ he ih =>
    by_cases hi : i = t
    · subst t; exact he.visible
    simpa using (ih hi).chain he.visible hij

theorem Visible.spread (h : Visible H K (single i j a) (single i j b))
    (hu : Access H K 1 1) : Access H K a b := by
  have row (t : C) (ht : i ≠ t) : Visible H K (single i t a) (single i t b) := by
    by_cases h₁ : j = t
    · subst t; exact h
    simpa using h.chain (hu j t h₁) ht
  intro k l hkl
  by_cases h₁ : i = k
  · subst k; exact row l hkl
  by_cases h₂ : i = l
  · subst l; exact (row k h₁).reverse (hu k i (Ne.symm h₁)) h₁
  simpa using (hu k i (Ne.symm h₁)).chain (row l h₂) hkl

omit [Algebra ℂ A] in
theorem drift_entry (H : Blocks C A) (i j : C) (a : A) :
    comm H (single i j a) i j = H i i * a - a * H j j := by
  simp [comm]

theorem Access.drift (h : Access H K a b) (hu : Access H K 1 1) (hne : i ≠ j) :
    Access H K (H i i * a - a * H j j) (K i i * b - b * K j j) := by
  have hz := (h i j hne).free.isolate hne
  rw [drift_entry, drift_entry] at hz
  exact hz.spread hu

theorem Connected.difference (h : Connected H K) (i j : C) :
    Access H K (H i i - H j j) (K i i - K j j) := by
  by_cases hne : i = j
  · subst j
    rw [sub_self, sub_self]
    intro s t _
    simpa using Visible.zero_of_mark (H := H) (K := K) i
  simpa using h.units.drift h.units hne
end Control

end Quench.LocalQuench
end
