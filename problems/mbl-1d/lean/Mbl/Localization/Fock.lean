module

public import Mbl.Localization.Majorana
public import Mbl.Memory.Ising

/-!
# Joint eigenvectors for all occupation patterns

A Majorana operator changes just one occupation. Applied to a normalized
vacuum, finite products of these operators give a normalized vector for
each configuration, with orthogonality forced by the occupation projectors.
The representation need not be irreducible.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Mbl.Memory.Ising

namespace CAR

variable {I B : Type*} [DecidableEq I] [CStarAlgebra B] (F : CAR I B)

theorem majorana_selfAdjoint (i : I) : IsSelfAdjoint (majorana (F.c i)) := by
  rw [IsSelfAdjoint, majorana, star_add, star_star, add_comm]

theorem majorana_unitary (i : I) : majorana (F.c i) ∈ unitary B := by
  have hs : majorana (F.c i) * majorana (F.c i) = 1 := by
    rw [majorana, add_mul, mul_add, mul_add, F.square_zero, ← star_mul, F.square_zero,
      star_zero, zero_add, add_zero, add_comm]
    exact F.mixed_self i
  rw [Unitary.mem_iff, (F.majorana_selfAdjoint i).star_eq]
  exact ⟨hs, hs⟩

/-- The occupation projector is complemented by the corresponding Majorana. -/
theorem majorana_flip (i : I) :
    occupation (F.c i) * majorana (F.c i) =
      majorana (F.c i) * (1 - occupation (F.c i)) := by
  have h : F.c i * star (F.c i) = 1 - occupation (F.c i) :=
    eq_sub_of_add_eq (F.mixed_self i)
  have ha : occupation (F.c i) * F.c i = 0 := by
    rw [occupation, mul_assoc, F.square_zero, mul_zero]
  have hb : star (F.c i) * occupation (F.c i) = 0 := by
    rw [occupation, ← mul_assoc, ← star_mul, F.square_zero, star_zero, zero_mul]
  have hc : F.c i * occupation (F.c i) = F.c i := by
    rw [occupation, ← mul_assoc, h, sub_mul, ha, sub_zero, one_mul]
  have hd : occupation (F.c i) * star (F.c i) = star (F.c i) := by
    rw [occupation, mul_assoc, h, mul_sub, hb, sub_zero, mul_one]
  rw [majorana, mul_add, hd, ha, mul_sub, mul_one, add_mul, hc, hb]
  abel

theorem majorana_other {i j : I} (h : i ≠ j) :
    Commute (occupation (F.c i)) (majorana (F.c j)) := by
  have hc : Commute (F.c j) (occupation (F.c i)) :=
    sub_eq_zero.mp ((F.quadratic j i i).trans (by simp [h.symm]))
  have hs := hc.star_star
  rw [(occupation_selfAdjoint _).star_eq] at hs
  exact (hs.add_left hc).symm

open scoped Matrix.Norms.L2Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (G : CAR I (Matrix κ κ ℂ))

/-- All occupations vanish on a normalized vacuum. -/
structure Vacuum (G : CAR I (Matrix κ κ ℂ)) (v : κ → ℂ) : Prop where
  unit : star v ⬝ᵥ v = 1
  empty : ∀ i, G.c i *ᵥ v = 0

/-- Filling any finite subset of the modes gives a normalized vector
in the corresponding joint eigenspace. -/
theorem fill {v : κ → ℂ} (hv : G.Vacuum v) (S : Finset I) :
    ∃ w : κ → ℂ, star w ⬝ᵥ w = 1 ∧
      ∀ i, occupation (G.c i) *ᵥ w = if i ∈ S then w else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨v, hv.unit, fun i => ?_⟩
    simp [occupation, ← Matrix.mulVec_mulVec, hv.empty]
  | @insert j S hj ih =>
    obtain ⟨w, hw, he⟩ := ih
    refine ⟨majorana (G.c j) *ᵥ w, ?_, fun i => ?_⟩
    · rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, (Unitary.mem_iff.mp (G.majorana_unitary j)).1,
        Matrix.one_mulVec, hw]
    · by_cases hij : i = j
      · subst i
        rw [Matrix.mulVec_mulVec, G.majorana_flip, ← Matrix.mulVec_mulVec,
          Matrix.sub_mulVec, Matrix.one_mulVec, he]
        simp [hj]
      · rw [Matrix.mulVec_mulVec, (G.majorana_other hij).eq, ← Matrix.mulVec_mulVec, he]
        by_cases his : i ∈ S <;> simp [hij, his]

/-- Normalized joint eigenvector with occupation bits given by a configuration. -/
structure Filled (G : CAR I (Matrix κ κ ℂ)) (x : Bits I) (w : κ → ℂ) : Prop where
  unit : star w ⬝ᵥ w = 1
  action : ∀ i, occupation (G.c i) *ᵥ w = if x i then w else 0

theorem exists_filled [Fintype I] {v : κ → ℂ} (hv : G.Vacuum v) (x : Bits I) :
    ∃ w, G.Filled x w := by
  obtain ⟨w, hw, he⟩ := G.fill hv (Finset.univ.filter fun i => x i = true)
  exact ⟨w, hw, fun i => by simpa using he i⟩

variable {G} {x y : Bits I} {v w : κ → ℂ}

/-- Two distinct bit strings have orthogonal joint eigenvectors, even
if their many-body energies agree. -/
theorem Filled.orthogonal (hx : G.Filled x v) (hy : G.Filled y w) (h : x ≠ y) :
    star v ⬝ᵥ w = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have he : star (occupation (G.c i) *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ occupation (G.c i) *ᵥ w := by
    rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, (occupation_selfAdjoint _).star_eq,
      Matrix.dotProduct_mulVec]
  rw [hx.action, hy.action] at he
  cases hxi : x i <;> cases hyi : y i <;> simp_all

end CAR

end Mbl.Localization
