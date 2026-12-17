import Kpz.YangianCorrected.RankOne
import Mathlib.Data.Finset.Card

/-!
# Sparse tests for a polynomial of bounded degree

We use additive differences to avoid any assumptions about a field of
coefficients. To test all sums of a given finite family of perturbations,
it suffices to test subfamilies of size at most the degree.
-/

noncomputable section
namespace Kpz.Yangian.Corrected

variable {X A : Type*} [AddCommMonoid X] [Ring A]

def DegreeAtMost : ℕ → (X → A) → Prop
  | 0, F => ∀ x y, F (x+y) = F x
  | n+1, F => ∀ z, DegreeAtMost n (fun x => F (x+z) - F x)

namespace DegreeAtMost

variable {m n : ℕ} {F G : X → A}

theorem const (c : A) : DegreeAtMost 0 (fun _ : X => c) :=
  fun _ _ => rfl

theorem shift (hf : DegreeAtMost m F) (w : X) : DegreeAtMost m (fun x => F (x+w)) := by
  induction m generalizing F with
  | zero => exact fun x y => by dsimp only; rw [add_right_comm, hf]
  | succ m ih =>
    intro z
    simpa only [add_right_comm _ w z] using ih (hf z)

theorem sub (hf : DegreeAtMost m F) (hg : DegreeAtMost m G) :
    DegreeAtMost m (fun x => F x - G x) := by
  induction m generalizing F G with
  | zero => exact fun x y => by dsimp only; rw [hf, hg]
  | succ m ih =>
    intro z
    have aux := ih (hf z) (hg z)
    convert aux using 1
    ext x
    dsimp only
    abel

theorem add (hf : DegreeAtMost m F) (hg : DegreeAtMost m G) :
    DegreeAtMost m (fun x => F x + G x) := by
  induction m generalizing F G with
  | zero => exact fun x y => by dsimp only; rw [hf, hg]
  | succ m ih =>
    intro z
    have aux := ih (hf z) (hg z)
    convert aux using 1
    ext x
    dsimp only
    abel

theorem succ (hf : DegreeAtMost m F) : DegreeAtMost (m+1) F :=
  fun z => (hf.shift z).sub hf

theorem mul (hf : DegreeAtMost m F) (hg : DegreeAtMost n G) :
    DegreeAtMost (m+n) (fun x => F x * G x) := by
  induction m generalizing n F G with
  | zero =>
    rw [zero_add]
    induction n generalizing G with
    | zero => exact fun x y => by dsimp only; rw [hf, hg]
    | succ n ih =>
      intro z
      convert ih (hg z) using 1
      ext x
      dsimp only
      rw [show F (x+z) = F x from hf x z, mul_sub]
  | succ m ih =>
    induction n generalizing G with
    | zero =>
      rw [add_zero]
      intro z
      have aux := ih (hf z) hg
      rw [add_zero] at aux
      convert aux using 1
      ext x
      dsimp only
      rw [show G (x+z) = G x from hg x z, sub_mul]
    | succ n ih' =>
      rw [Nat.add_succ]
      intro z
      have u := ih (hf z) (hg.shift z)
      rw [← Nat.succ_add_eq_add_succ] at u
      convert u.add (ih' (hg z)) using 1
      ext x
      noncomm_ring

theorem commutator (hf : DegreeAtMost m F) (hg : DegreeAtMost n G) :
    DegreeAtMost (m+n) (fun x => ⁅F x, G x⁆) :=
  (hf.mul hg).sub (by rw [add_comm]; exact hg.mul hf)

end DegreeAtMost

theorem DegreeAtMost.sum_zero {m : ℕ} {F : X → A} (hf : DegreeAtMost m F)
    {ι : Type*} (x : X) (u : ι → X) (s : Finset ι)
    (h : ∀ t ⊆ s, t.card ≤ m → F (x + ∑ i ∈ t, u i) = 0) :
    F (x + ∑ i ∈ s, u i) = 0 := by
  classical
  induction m generalizing F s with
  | zero =>
    rw [hf]
    simpa using h ∅ (Finset.empty_subset s) le_rfl
  | succ m ih =>
    induction s using Finset.induction_on with
    | empty => exact h ∅ (by rfl) (Nat.zero_le _)
    | @insert i s hi hprev =>
      have hs : ∀ t ⊆ s, t.card ≤ m+1 → F (x + ∑ j ∈ t, u j) = 0 :=
        fun t ht => h t (ht.trans (Finset.subset_insert i s))
      have aux := ih (hf (u i)) s (fun t ht hm => by
        have hi' : i ∉ t := fun h => hi (ht h)
        rw [add_assoc, add_comm _ (u i), ← Finset.sum_insert hi',
          h _ (Finset.insert_subset_insert i ht) (by simpa [hi'] using hm),
          hs t ht (hm.trans (Nat.le_succ _)), sub_self])
      rw [Finset.sum_insert hi, add_comm (u i), ← add_assoc, sub_eq_zero.mp aux]
      exact hprev hs

theorem degree_axis (i : Axis) :
    DegreeAtMost 1 (fun j : Triple A => j i) := by
  intro y x z
  simp only [Pi.add_apply, add_sub_cancel_left]

open Axis

theorem degree_residual (q : Triple A) : DegreeAtMost 3 (residual q) := by
  have e1 := degree_axis (A:=A) e
  have f1 := degree_axis (A:=A) f
  have h1 := degree_axis (A:=A) h
  have l := ((DegreeAtMost.const (X:=Triple A) (q f)).mul e1).sub (f1.mul (.const (q e)))
  exact ((e1.commutator f1).commutator h1).sub
    (((DegreeAtMost.const 4).mul (l.mul (.const (q h)))).succ.succ)


end Kpz.Yangian.Corrected

