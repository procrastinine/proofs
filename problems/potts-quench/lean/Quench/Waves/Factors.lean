module

public import Quench.Waves.Sites

/-!
# Plane waves with one factor for each inversion
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}

/-- The index records the rapidity. Each configuration assigns sites to rapidities. -/
structure Packet (n : ℕ) where
  a : Fin n → ℂ
  r : Fin n → Fin n → ℂ

namespace Packet

variable {D : Packet n} {d t : ℂ}

/-- Three local identities and the phase gained on traversing the ring. -/
structure Law (D : Packet n) (d t : ℂ) : Prop where
  plane : ∀ i, D.a i ≠ 0
  reciprocal : ∀ i j, i ≠ j → D.r i j * D.r j i = 1
  contact : ∀ i j, i ≠ j →
    1 + D.a i * D.a j + 2*d*D.a j +
      D.r i j * (1 + D.a i * D.a j + 2*d*D.a i) = 0
  around : ∀ i, D.a i ^ (2*n) * ∏ j ∈ univ.erase i, D.r i j = t

def factors (D : Packet n) (x : Fin n → ℕ) : ℂ :=
  ∏ i, ∏ j ∈ Ioi i, (if x i < x j then 1 else D.r i j)

def term (D : Packet n) (x : Fin n → ℕ) : ℂ :=
  D.factors x * ∏ i, D.a i ^ x i

def energy (D : Packet n) (d : ℂ) : ℂ := ∑ i, (2*d + D.a i + (D.a i)⁻¹)

/-- A directed pair contributes exactly when its order changes. -/
def turn (D : Packet n) (x y : Fin n → ℕ) (i j : Fin n) :=
  if x i < x j ∧ y j < y i then D.r i j else 1

private theorem directed (f : Fin n → Fin n → ℂ) (h : ∀ i, f i i = 1) :
    (∏ i, ∏ j, f i j) = ∏ i, ∏ j ∈ Ioi i, (f i j * f j i) := by
  have he (i j : Fin n) : f i j =
      (if i < j then f i j else 1) * (if j < i then f i j else 1) := by
    rcases lt_trichotomy i j with l|rfl|l
    · simp [l,l.not_gt]
    · simp [h]
    simp [l,l.not_gt]
  calc
    _ = ∏ i, ∏ j, (if i < j then f i j else 1) * (if j < i then f i j else 1) :=
      prod_congr rfl fun i _ => prod_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [prod_mul_distrib]
      congr 1
      · simp [← prod_filter,show ∀ i : Fin n, univ.filter (i < ·) = Ioi i by
          intro i; ext j; simp]
      rw [Finset.prod_comm (s := univ) (t := univ)]
      simp [← prod_filter,show ∀ i : Fin n, univ.filter (i < ·) = Ioi i by
          intro i; ext j; simp]

theorem Law.change (h : D.Law d t) {x y : Fin n → ℕ}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    D.factors y = D.factors x * ∏ i, ∏ j, D.turn x y i j := by
  rw [directed _ (by intro i; simp [turn]),factors,factors,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have he := (mem_Ioi.mp hj).ne
  rcases lt_or_gt_of_ne (hx.ne he) with l|l <;>
    rcases lt_or_gt_of_ne (hy.ne he) with r|r <;>
      simp [turn,l,l.not_gt,r,r.not_gt,h.reciprocal i j he]

end Packet

end Quench.Bethe
end
