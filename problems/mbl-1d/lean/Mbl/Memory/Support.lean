module

public import Mbl.Memory.Region

/-!
# Operator support in a product basis

An operator supported on a region has no transitions changing the
exterior. Its entries are also invariant under relabeling the exterior
coordinates simultaneously in the two configurations. These properties
are stable under multiplication. Operators on disjoint regions commute.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

open Ising

namespace ProductSystem

variable {I : Type*} {σ : I → Type*} {S T : Finset I}

/-- Matrices in the configuration basis of a finite quantum system. -/
abbrev Op (σ : I → Type*) := Matrix (Config σ) (Config σ) ℂ

/-- A permutation of the states at each individual site. -/
abbrev Relabel (σ : I → Type*) := (i : I) → Equiv.Perm (σ i)

/-- Apply local permutations simultaneously. -/
def relabel (g : Relabel σ) (x : Config σ) : Config σ := fun i => g i (x i)

/-- Matrix support, including the absence of diagonal dependence on
exterior coordinates. -/
structure OnSites (S : Finset I) (A : Op σ) : Prop where
  support : ∀ x y, A x y ≠ 0 → Outside S x y
  fixed : ∀ g : Relabel σ, (∀ i ∈ S, ∀ v, g i v = v) →
    ∀ x y, A (relabel g x) (relabel g y) = A x y

variable {A B : Op σ}

theorem OnSites.mono (h : OnSites S A) (hst : S ⊆ T) : OnSites T A where
  support x y he := (h.support x y he).mono hst
  fixed g hg := h.fixed g (fun i hi => hg i (hst hi))

theorem OnSites.add (ha : OnSites S A) (hb : OnSites S B) : OnSites S (A + B) where
  support x y he := by
    by_cases hz : A x y = 0
    · exact hb.support x y (by simpa [Matrix.add_apply, hz] using he)
    · exact ha.support x y hz
  fixed g hg x y := by simp only [Matrix.add_apply, ha.fixed g hg, hb.fixed g hg]

theorem OnSites.sub (ha : OnSites S A) (hb : OnSites S B) : OnSites S (A - B) where
  support x y he := by
    by_cases hz : A x y = 0
    · exact hb.support x y (by simpa [Matrix.sub_apply, hz] using he)
    · exact ha.support x y hz
  fixed g hg x y := by simp only [Matrix.sub_apply, ha.fixed g hg, hb.fixed g hg]

theorem onSites_sum {L : Type*} (s : Finset L) {F : L → Op σ}
    (h : ∀ l ∈ s, OnSites S (F l)) : OnSites S (∑ l ∈ s, F l) where
  support x y he := by
    by_contra hn
    refine he ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun l hl => ?_
    by_contra ha
    exact hn ((h l hl).support x y ha)
  fixed g hg x y := by
    rw [Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun l hl => (h l hl).fixed g hg x y

theorem onSites_zero (S : Finset I) : OnSites S (0 : Op σ) where
  support _ _ h := (h rfl).elim
  fixed _ _ _ _ := rfl

variable [DecidableEq I] [Fintype I] [∀ i, Fintype (σ i)]

theorem OnSites.mul (ha : OnSites S A) (hb : OnSites S B) : OnSites S (A * B) where
  support x y he := by
    by_contra hn
    apply he
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases haz : A x z = 0
    · rw [haz, zero_mul]
    · have hbz : B z y = 0 := by
        by_contra h
        exact hn ((ha.support _ _ haz).trans (hb.support _ _ h))
      rw [hbz, mul_zero]
  fixed g hg x y := by
    rw [Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (Equiv.piCongrRight g)
        (fun z => A (relabel g x) z * B z (relabel g y))]
    refine Finset.sum_congr rfl fun z _ => ?_
    change A (relabel g x) (relabel g z) * B (relabel g z) (relabel g y) = _
    rw [ha.fixed g hg, hb.fixed g hg]

/-- For disjoint factors there is a unique possible intermediate
configuration in a product matrix element. -/
theorem OnSites.disjoint_mul (ha : OnSites S A) (hb : OnSites T B)
    (hst : Disjoint S T) (x y : Config σ) :
    (A * B) x y = A x (fun i => if i ∈ S then y i else x i) *
      B (fun i => if i ∈ S then y i else x i) y := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single
  · intro z _ hz
    by_cases he : A x z = 0
    · rw [he, zero_mul]
    · by_cases hf : B z y = 0
      · rw [hf, mul_zero]
      · exfalso
        apply hz
        funext i
        by_cases hi : i ∈ S
        · rw [ite_eq_left hi]
          exact hb.support _ _ hf i (Finset.disjoint_left.mp hst hi)
        · rw [ite_eq_right hi]
          exact (ha.support _ _ he i hi).symm
  · simp

variable [∀ i, DecidableEq (σ i)]

/-- The matrix definition implies exact commutation on disjoint
regions, without restrictions on the entries of either operator. -/
theorem OnSites.commute (ha : OnSites S A) (hb : OnSites T B) (hst : Disjoint S T) :
    Commute A B := by
  classical
  let U := Finset.univ \ S
  have htu : T ⊆ U := fun i hi => Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, Finset.disjoint_right.mp hst hi⟩
  have hsu : Disjoint S U := Finset.disjoint_left.mpr fun _ hi hm => (Finset.mem_sdiff.mp hm).2 hi
  have hu := hb.mono htu
  apply Matrix.ext
  intro x y
  let z : Config σ := fun i => if i ∈ S then y i else x i
  let w : Config σ := fun i => if i ∈ U then y i else x i
  let g : Relabel σ := fun i => if i ∈ S then Equiv.refl _ else Equiv.swap (x i) (y i)
  let f : Relabel σ := fun i => if i ∈ S then Equiv.swap (x i) (y i) else Equiv.refl _
  have hg : ∀ i ∈ S, ∀ v, g i v = v := fun i hi v => by simp [g, hi]
  have hf : ∀ i ∈ U, ∀ v, f i v = v := fun i hi v => by
    simp [f, (Finset.mem_sdiff.mp hi).2]
  have hgx : relabel g x = w := by
    funext i
    by_cases hi : i ∈ S <;> simp [relabel, g, w, U, hi]
  have hgz : relabel g z = y := by
    funext i
    by_cases hi : i ∈ S <;> simp [relabel, g, z, hi]
  have hfx : relabel f x = z := by
    funext i
    by_cases hi : i ∈ S <;> simp [relabel, f, z, hi]
  have hfw : relabel f w = y := by
    funext i
    by_cases hi : i ∈ S <;> simp [relabel, f, w, U, hi]
  rw [ha.disjoint_mul hu hsu, hu.disjoint_mul ha hsu.symm]
  change A x z * B z y = B x w * A w y
  have ha' := ha.fixed g hg x z
  have hb' := hu.fixed f hf x w
  rw [hgx, hgz] at ha'
  rw [hfx, hfw] at hb'
  rw [ha', hb', mul_comm]

end ProductSystem
end Mbl.Memory
