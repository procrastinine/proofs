module

public import Squeezing.RadiusGeometry

@[expose] public section

/-!
# Finite displacements commute with a torus inclusion away from its boundary
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

namespace Cells
open GraphEnergy.Torus (Point step step_neg interval interval_size point_card)
variable {D L s M R n u k : ℕ}


structure Move (D R s : ℕ) where
  jump : Fin D → ℕ
  bound : ∀ i, jump i ≤ R
  slot : Fin s
  direction : Bool

namespace Move
variable [NeZero L]

def base (u : Move D R s) (L : ℕ) [NeZero L] : Sites D L s :=
  (fun i => Fin.ofNat L (u.jump i),u.slot)

variable [NeZero s]

def displacement (u : Move D R s) (L : ℕ) [NeZero L] : Sites D L s :=
  if u.direction then u.base L else -u.base L

def reverse (u : Move D R s) : Move D R s := {u with direction := !u.direction}

omit [NeZero s] in
theorem displacement_reverse (u : Move D R s) :
    u.reverse.displacement L = -u.displacement L := by
  cases h : u.direction <;> simp [displacement,reverse,base,h]

def route (u : Move D R s) (e : Fin N ≃ Sites D L s) : Equiv.Perm (Fin N) :=
  e.trans ((Equiv.addRight (u.displacement L)).trans e.symm)

theorem route_at (u : Move D R s) (e : Fin N ≃ Sites D L s) (i : Fin N) :
    e (u.route e i) = e i + u.displacement L := e.apply_symm_apply _

theorem route_reverse (u : Move D R s) (e : Fin N ≃ Sites D L s) (i j : Fin N) :
    u.reverse.route e i = j ↔ u.route e j = i := by
  rw [←e.injective.eq_iff (a:=u.reverse.route e i),←e.injective.eq_iff (a:=u.route e j),
    route_at,route_at,displacement_reverse,←sub_eq_add_neg,sub_eq_iff_eq_add,eq_comm]

theorem route_dist (u : Move D R s) (e : Fin N ≃ Sites D L s) (i : Fin N) :
    dist (e (u.route e i)) (e i) ≤ R := by
  rw [route_at]
  refine dist_le.mpr fun l => ?_
  have ht : step (Fin.ofNat L (u.jump l)) ≤ R :=
    (min_le_left _ _).trans ((Nat.mod_le (u.jump l) L).trans (u.bound l))
  change step ((e i).1 l + (u.displacement L).1 l - (e i).1 l) ≤ R
  rw [add_sub_cancel_left]
  unfold displacement
  split
  · exact ht
  change step (-Fin.ofNat L (u.jump l)) ≤ R
  rwa [step_neg]

variable [NeZero M]

omit [NeZero s] in
theorem val_add (u : Move D R s) (x : Fin M) (l : Fin D)
    (h1 : R ≤ x.val) (h2 : x.val + R < M) :
    (x+(u.displacement M).1 l).val =
      if u.direction then x.val+u.jump l else x.val-u.jump l := by
  have hj := u.bound l
  have hu : (Fin.ofNat M (u.jump l)).val = u.jump l :=
    Nat.mod_eq_of_lt (by omega)
  unfold displacement
  split
  · change (x + Fin.ofNat M (u.jump l)).val = _
    rw [Fin.val_add_eq_of_add_lt (by omega),hu]
  change (x + -Fin.ofNat M (u.jump l)).val = _
  rw [←sub_eq_add_neg,Fin.sub_val_of_le (show Fin.ofNat M (u.jump l) ≤ x from
    Fin.le_iff_val_le_val.mpr (hu.le.trans (hj.trans h1))),hu]

theorem remains (u : Move D R s) (f : Fin n ≃ Sites D M s) (m : ℕ) (i : Fin n)
    (hi : inside f R (m+1) i) : inside f R m (u.route f i) := by
  intro l
  rw [route_at]
  have hx := hi l
  rw [Nat.succ_mul] at hx
  have hj := u.bound l
  change m*R ≤ ((f i).1 l + (u.displacement M).1 l).val ∧
    ((f i).1 l + (u.displacement M).1 l).val + m*R < M
  rw [u.val_add _ _ (by omega) (by omega)]
  split <;> omega

theorem lift_route (u : Move D R s) (e : Fin N ≃ Sites D L s) (f : Fin n ≃ Sites D M s)
    (h : M ≤ L) (z : Sites D L s) (m : ℕ) (i : Fin n) (hi : inside f R (m+1) i) :
    u.route e (tile e f h z i) = tile e f h z (u.route f i) := by
  apply e.injective
  rw [route_at,tile_at,tile_at,route_at,add_assoc]
  congr 1
  apply Prod.ext
  · funext l
    apply Fin.ext
    change (Fin.castLE h ((f i).1 l) + (u.displacement L).1 l).val =
      (Fin.castLE h ((f i).1 l + (u.displacement M).1 l)).val
    have hx := hi l
    rw [Nat.succ_mul] at hx
    rw [Fin.val_castLE,u.val_add _ _ (by rw [Fin.val_castLE]; omega)
      (by rw [Fin.val_castLE]; omega),u.val_add _ _ (by omega) (by omega),Fin.val_castLE]
  change (f i).2 + (u.displacement L).2 = (f i).2 + (u.displacement M).2
  unfold displacement
  split <;> rfl

end Move

end Cells
end Squeezing.Radius
