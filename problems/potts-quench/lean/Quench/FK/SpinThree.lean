module

public import Quench.FK.Winding
public import Quench.Three.Fusion.Local

/-!
# A three-colour spin in the transposition sector

The colour zero is fixed, so on an odd cluster its centred indicator has
value two thirds. The cluster itself costs one third of its untwisted
weight. These constants are independent of the graph and its edge odds.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three

open Quench.FK

def transposition : Seam Colour where
  g := Equiv.swap 1 2
  square := Equiv.swap_mul_self _ _
  ne := fun h => by
    have he := DFunLike.congr_fun h (1 : Colour)
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at he
    exact (by decide : (2 : Colour) ≠ 1) he

def spinMark (a : Colour) := δ a 0 - 1/3

theorem transposition_neg (a : Colour) : transposition.g a = -a := by
  fin_cases a <;> decide

theorem spin_fixed (a : Colour) : transposition.g a = a ↔ a = 0 := by
  fin_cases a <;> decide

theorem spin_invariant (a : Colour) : spinMark (transposition.g a) = spinMark a := by
  simp [spinMark, δ, transposition_neg]

theorem spin_centred : ∑ a, spinMark a = 0 := by
  norm_num [spinMark, δ, sum_sub_distrib, Colour]

theorem spin_fixedCount : transposition.fixedCount = 1 := by
  simp [Seam.fixedCount, spin_fixed]

theorem spin_factor : transposition.factor = 1/3 := by
  norm_num [Seam.factor, spin_fixedCount, q, Colour]

theorem spin_odd :
    (∑ a, if transposition.g a = a then spinMark a else 0) = 2/3 * transposition.fixedCount := by
  simp [spin_fixed, spin_fixedCount, spinMark]
  norm_num

variable {V E : Type*} [Fintype V] [DecidableEq V]
  (P : Model V E) (T : Finset E) (χ : E → Bool) (x : V)

theorem spin_twist (hq : P.q = 3) :
    P.twistTotal (transposition.twist χ) T (fun c => spinMark (c x)) =
      P.Z ⊥ T * (2 / 3 * P.mean ⊥ T (transposition.marked P.ends χ x)) :=
  transposition.twist_mark χ T x P (by norm_num [q, Colour, hq]) spinMark (2/3)
    spin_centred spin_invariant spin_odd

theorem spin_sandwich [DecidableEq E] (hq : P.q = 3) :
    P.twistTotal (transposition.twist χ) T (fun c => spinMark (c x)) ∈ Set.Icc
      (P.Z ⊥ T * (2 / 9 * (P.mean ⊥ T (transposition.winds P.ends χ x) *
        P.mean ⊥ T (transposition.joined P.ends χ T))))
      (P.Z ⊥ T * (2 / 9 * P.mean ⊥ T (transposition.winds P.ends χ x))) := by
  rw [spin_twist P T χ x hq]
  have hl := transposition.lower χ T x P
  have hu := transposition.upper χ T x P
  rw [spin_factor] at hl hu
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) (P.Z_pos ⊥ T).le,
    mul_le_mul_of_nonneg_left (by linarith) (P.Z_pos ⊥ T).le⟩

end Quench.Potts.Three
