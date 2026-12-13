module

public import Mbl.Localization.Majorana
public import Mathlib.Logic.Equiv.Fintype

/-!
# Assigning all the mode occupations to sites

At every site with leakage below one, a dominant mode has more than half
its mass there. Distinct such sites therefore use distinct modes. The
assignment extends to a permutation of the whole chain, so a single
family of exact commuting signs works for all good sites at once.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset

variable {I B : Type*} [DecidableEq I] [Fintype I] [CStarAlgebra B]
    {H : Matrix I I ℝ}

namespace Modes

variable (U : Modes H)

theorem entry_pair (a : I) {i j : I} (h : i ≠ j) :
    U.entry a i ^ 2 + U.entry a j ^ 2 ≤ 1 := by
  have ht := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i, j} : Finset I))
    (f := fun k => U.entry a k ^ 2) (fun _ _ _ => sq_nonneg _)
  simpa [h, U.row_sum] using ht.trans_eq (U.row_sum a)

/-- There is a single relabeling that selects dominant modes at all sites
where the leakage is below one. -/
theorem exists_assignment :
    ∃ σ : Equiv.Perm I, ∀ i, U.leakage i < 1 → U.Dominant i (σ i) := by
  let S := {i // U.leakage i < 1}
  choose f hf using fun i : S => U.exists_dominant i.val
  have hinj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    by_contra hn
    have hi := (hf i).majority i.prop
    rw [h] at hi
    linarith [(hf j).majority j.prop, U.entry_pair (f j) hn]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : S => i.val) f
    Subtype.val_injective hinj
  refine ⟨σ, fun i hi => ?_⟩
  have he : σ i = f ⟨i, hi⟩ := hσ ⟨i, hi⟩
  exact he.symm ▸ hf ⟨i, hi⟩

/-- A choice of site labels for the modes on the entire chain. -/
def assignment : Equiv.Perm I := U.exists_assignment.choose

theorem assigned (i : I) (h : U.leakage i < 1) : U.Dominant i (U.assignment i) :=
  U.exists_assignment.choose_spec i h

end Modes

namespace CAR

variable (F : CAR I B) (U : Modes H)

/-- Orthogonal rotation followed by the relabeling of the modes. -/
def localized : CAR I B where
  c i := (F.rotate U).c (U.assignment i)
  anti _ _ := (F.rotate U).anti _ _
  mixed i j := by simpa using (F.rotate U).mixed (U.assignment i) (U.assignment j)

/-- Signed mode occupation with a site label. -/
def integral (i : I) : B := charge ((F.localized U).c i)

theorem integral_selfAdjoint (i : I) : IsSelfAdjoint (F.integral U i) :=
  charge_selfAdjoint _

theorem integral_sq (i : I) : F.integral U i * F.integral U i = 1 :=
  (F.localized U).charge_sq i

theorem integral_commute (i j : I) : Commute (F.integral U i) (F.integral U j) :=
  (F.localized U).charge_commute i j

theorem integral_conserved (i : I) : Commute (F.lift H) (F.integral U i) :=
  F.conserved U (U.assignment i)

/-- Each relabeled mode is a good copy of the corresponding bare spin
whenever the site's total off-diagonal correlator is small. -/
theorem integral_close (i : I) (h : U.leakage i < 1) :
    ‖charge (F.c i) - F.integral U i‖ ≤ 2 * U.leakage i :=
  F.dominant_close (U.assigned i h)

/-- Exact decomposition of the many-body Hamiltonian with the new labels. -/
theorem localized_diagonalization :
    F.lift H = ∑ i, U.energy (U.assignment i) • occupation ((F.localized U).c i) := by
  rw [F.diagonalization U]
  exact (Equiv.sum_comp U.assignment (fun a => U.energy a • occupation ((F.rotate U).c a))).symm

end CAR

end Mbl.Localization
