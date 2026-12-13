import Kpz.Profile.ScatterSquare
import Kpz.LaxFamily.WedgeReal
import Kpz.LaxFamily.WedgeRep

/-!
# The exterior highest vector

Choose the wedge of the first a basis vectors. The occupation formula
for the existing fermionic matrix units shows that moving an absent
colour, or moving onto a different occupied colour, gives zero. Each
occupied diagonal acts by one.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Profile.Scatter

variable {d a n : ℕ}

def firstSubset (ha : a ≤ d) : WIdx d a :=
  ⟨univ.filter fun i : Fin d => i.val < a, occupied_count ha⟩

lemma firstSubset_mem (ha : a ≤ d) (i : Fin d) :
    i ∈ (firstSubset ha).val ↔ i.val < a := by simp [firstSubset]

variable (w : Fin n ≃ WIdx d a) (ha : a ≤ d)

def wedgeVector : Fin n → ℂ := Pi.single (w.symm (firstSubset ha)) 1

lemma wedgeVector_unit : star (wedgeVector w ha) ⬝ᵥ wedgeVector w ha = 1 := by
  simp [wedgeVector]

lemma wedgeVector_outside (i : Fin d) (hi : a ≤ i.val) (j : Fin d) :
    wedgeE w j i *ᵥ wedgeVector w ha = 0 := by
  rw [wedgeVector, mulVec_single_one]
  funext x
  change wedgeE w j i x (w.symm (firstSubset ha)) = 0
  rw [wedgeE_apply, Equiv.apply_symm_apply, ite_eq_right]
  intro h
  exact (not_lt.mpr hi) ((firstSubset_mem ha i).mp h.1)

lemma wedgeVector_inside (j : Fin d) (hj : j.val < a) (i : Fin d) :
    wedgeE w j i *ᵥ wedgeVector w ha =
      if i = j then ((1 : ℕ) : ℂ) • wedgeVector w ha else 0 := by
  rw [wedgeVector, mulVec_single_one]
  funext x
  by_cases hij : i = j
  · subst i
    rw [ite_eq_left rfl, Nat.cast_one, one_smul, Pi.single_apply]
    change wedgeE w j j x (w.symm (firstSubset ha)) = _
    rw [wedgeE_diag_apply]
    by_cases he : x = w.symm (firstSubset ha)
    · subst x
      simp [firstSubset_mem, hj]
    simp [he]
  rw [ite_eq_right hij]
  change wedgeE w j i x (w.symm (firstSubset ha)) = 0
  rw [wedgeE_apply, Equiv.apply_symm_apply, ite_eq_right]
  intro h
  have hm : j ∈ (firstSubset ha).val.erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, (firstSubset_mem ha j).mpr hj⟩
  rw [h.2.2] at hm
  exact Finset.notMem_erase j _ hm

/-- A single column of height a. -/
def exteriorColumn : Primitive (Fin n) d a 1 where
  X := Matrix.of fun i j => wedgeE w j i
  ξ := wedgeVector w ha
  herm := by
    apply Matrix.ext
    intro i j
    exact wedgeE_conjTranspose w i j
  bracket i j k l := wedgeE_comm w j i l k
  unit := wedgeVector_unit w ha
  hw := ⟨wedgeVector_outside w ha, wedgeVector_inside w ha⟩

end Kpz.Profile.Scatter
