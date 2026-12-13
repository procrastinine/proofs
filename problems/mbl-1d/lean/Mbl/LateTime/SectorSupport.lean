module

public import Mbl.LateTime.SectorCycle
public import Mbl.LateTime.Measurement

/-!
# Restricting the support of a measurement across sectors

A phase monomial from a squared commutator involves two transitions
of the evolved observable. If there are no sectors of size two, a
nonconstant monomial surviving the sector averages would require
a path of at most two transitions between distinct singleton sectors.
-/

@[expose] public section
noncomputable section

open Matrix

namespace Mbl.LateTime

open Nonresonance

variable {ι κ : Type*} {s : ι → κ} {A : Matrix ι ι ℂ}

/-- One step of the undirected support of A, allowing a stationary step. -/
def Step (A : Matrix ι ι ℂ) (i j : ι) := i = j ∨ A i j ≠ 0 ∨ A j i ≠ 0

lemma Step.reverse {i j : ι} (h : Step A i j) : Step A j i :=
  h.elim (fun e => Or.inl e.symm) (fun a => Or.inr a.symm)

/-- No two-step path between distinct one-dimensional sectors. -/
def SeparatedSingletons (s : ι → κ) (A : Matrix ι ι ℂ) : Prop :=
  ∀ i j k, Alone s i → Alone s k → Step A i j → Step A j k → i = k

theorem SeparatedSingletons.of_charge (q : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ i k, Alone s i → Alone s k → i ≠ k → 2*L < |q i - q k|)
    (ha : ∀ i j, A i j ≠ 0 → |q i - q j| ≤ L) : SeparatedSingletons s A := by
  have hb (i j) (h : Step A i j) : |q i - q j| ≤ L := by
    rcases h with rfl | h | h
    · simpa using hL
    · exact ha _ _ h
    · rw [abs_sub_comm]; exact ha _ _ h
  intro i j k hi hk hij hjk
  by_contra hn
  exact (hs i k hi hk hn).not_ge (by
    linarith [hb _ _ hij,hb _ _ hjk,abs_sub_le (q i) (q j) (q k)])

variable [DecidableEq ι]

def pairCoefficient (i j k l : ι) : ι → ℤ :=
  Pi.single i 1 + Pi.single k 1 - Pi.single j 1 - Pi.single l 1

private lemma unmatched_index
    (hs : ∀ i j, s i = s j → i ≠ j → ∃ k, s i = s k ∧ k ≠ i ∧ k ≠ j)
    {i j k l : ι} (h : ∀ x y, s x = s y →
      pairCoefficient i j k l x = pairCoefficient i j k l y)
    (hij : i ≠ j) (hil : i ≠ l) : Alone s i := by
  refine alone_of_two hs i k fun x hx => ?_
  by_contra! hn
  have hh := h i x hx
  simp only [pairCoefficient, Pi.add_apply, Pi.sub_apply, Pi.single_apply,
    ite_eq_right hij, ite_eq_right hil, ite_eq_right hn.1, ite_eq_right hn.2] at hh
  split_ifs at hh <;> omega

private lemma lone_transition
    (hs : ∀ i j, s i = s j → i ≠ j → ∃ k, s i = s k ∧ k ≠ i ∧ k ≠ j)
    (ha : SeparatedSingletons s A) {i j k : ι} (hij : Step A i j) (hjk : Step A j k)
    (h : ∀ x y, s x = s y →
      (Pi.single i 1 - Pi.single k 1 : ι → ℤ) x = (Pi.single i 1 - Pi.single k 1 : ι → ℤ) y) :
    i = k := by
  by_contra hn
  have hi : Alone s i := by
    refine alone_of_two hs i i fun x hx => ?_
    by_contra! he
    have hh := h i x hx
    simp only [Pi.sub_apply, Pi.single_apply, ite_eq_right hn, ite_eq_right he.1] at hh
    split_ifs at hh <;> omega
  have hk : Alone s k := by
    refine alone_of_two hs k k fun x hx => ?_
    by_contra! he
    have hh := h k x hx
    simp only [Pi.sub_apply, Pi.single_apply, ite_eq_right (Ne.symm hn), ite_eq_right he.1] at hh
    split_ifs at hh <;> omega
  exact hn (ha i j k hi hk hij hjk)

theorem SeparatedSingletons.cancel
    (ha : SeparatedSingletons s A)
    (hs : ∀ i j, s i = s j → i ≠ j → ∃ k, s i = s k ∧ k ≠ i ∧ k ≠ j)
    {i j k l : ι} (hij : Step A i j) (hkl : Step A k l)
    (h : ∀ x y, s x = s y → pairCoefficient i j k l x = pairCoefficient i j k l y) :
    pairCoefficient i j k l = 0 := by
  by_cases he : i = j
  · subst j
    have he : pairCoefficient i i k l = (Pi.single k 1 - Pi.single l 1 : ι → ℤ) := by
      unfold pairCoefficient; abel
    rw [he]
    simp_rw [he] at h
    rw [lone_transition hs ha (Or.inl rfl) hkl h, sub_self]
  by_cases hl : i = l
  · subst l
    have he : pairCoefficient i j k i = (Pi.single k 1 - Pi.single j 1 : ι → ℤ) := by
      unfold pairCoefficient; abel
    rw [he]
    simp_rw [he] at h
    rw [lone_transition hs ha hkl hij h, sub_self]
  by_cases hk : j = k
  · subst k
    have he : pairCoefficient i j j l = (Pi.single i 1 - Pi.single l 1 : ι → ℤ) := by
      unfold pairCoefficient; abel
    rw [he]
    simp_rw [he] at h
    rw [lone_transition hs ha hij hkl h, sub_self]
  have hi := unmatched_index hs h he hl
  have heq : pairCoefficient j i l k = -pairCoefficient i j k l := by
    unfold pairCoefficient; abel
  have hj := unmatched_index (i := j) (j := i) (k := l) (l := k) hs
    (fun x y hxy => by rw [heq, Pi.neg_apply, Pi.neg_apply, h x y hxy]) (Ne.symm he) hk
  exact (he (ha i j j hi hj hij (Or.inl rfl))).elim

end Mbl.LateTime
