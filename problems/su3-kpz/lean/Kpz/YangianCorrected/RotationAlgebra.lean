import Kpz.YangianCorrected.RotationJet

/-!
# A quadratic formula for the rotation of an observable

The normalized spin components commute up to inverse spin. For the
cross product by this spin we retain the resulting error explicitly,
so the identity holds for every positive spin size.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Rotation

open Fundamental Fundamental.Braid PowerSeries Cartesian
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [Ring A] [Algebra ℂ A] {s : ℕ}

def turn (R : Cartesian A) : Module.End ℂ (Cartesian A) where
  toFun X := cross R X
  map_add' X Y := by funext i; fin_cases i <;> simp [cross,mul_add] <;> abel
  map_smul' c X := by funext i; fin_cases i <;>
    simp [cross,smul_sub]

lemma turn_add (R S X : Cartesian A) :
    turn (R + S) X = turn R X + turn S X := by
  funext i
  fin_cases i <;> simp [turn,cross,add_mul] <;> abel

lemma turn_sub (R S X : Cartesian A) :
    turn (R - S) X = turn R X - turn S X := by
  funext i
  fin_cases i <;> simp [turn,cross,sub_mul] <;> abel

lemma turn_smul (c : ℂ) (R X : Cartesian A) :
    turn (c • R) X = c • turn R X := by
  funext i
  fin_cases i <;> simp [turn,cross,smul_sub]

def dot (R X : Cartesian A) := ∑ i, R i * X i

def radial (R X : Cartesian A) : Cartesian A := fun i => R i * dot R X

structure Normalized (R : Cartesian A) (c w : ℂ) : Prop where
  square : dot R R = c • (1:A)
  xy : R 0 * R 1 - R 1 * R 0 = w • R 2
  yz : R 1 * R 2 - R 2 * R 1 = w • R 0
  zx : R 2 * R 0 - R 0 * R 2 = w • R 1

variable {R : Cartesian A} {c w : ℂ}

lemma Normalized.turn_radial (h : Normalized R c w) (X : Cartesian A) :
    turn R (radial R X) = w • radial R X := by
  funext i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    simp only [turn,LinearMap.coe_mk,AddHom.coe_mk,cross,radial,Pi.smul_apply,
      ← mul_assoc,← sub_mul,h.xy,h.yz,h.zx,smul_mul_assoc]

lemma Normalized.turn_square (h : Normalized R c w) (X : Cartesian A) :
    turn R (turn R X) = radial R X + w • turn R X - c • X := by
  have h₁ (i : Fin 3) : dot R R * X i = c • X i := by
    rw [h.square,smul_mul_assoc,one_mul]
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,← h₁ i]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    simp only [radial,dot,Fin.sum_univ_three,turn,LinearMap.coe_mk,AddHom.coe_mk,cross,
      smul_sub,← smul_mul_assoc,← h.xy,← h.yz,← h.zx] <;> noncomm_ring

lemma Normalized.turn_cube (h : Normalized R c w) (X : Cartesian A) :
    turn R (turn R (turn R X)) + c • turn R X =
      w • (radial R X + turn R (turn R X)) := by
  conv_lhs => rw [h.turn_square X,map_sub,map_add,map_smul,map_smul,
    h.turn_radial,sub_add_cancel]
  rw [smul_add]

def scalarFactor (c z : ℂ) := 1 + z^2*c

def leading (R Q : Cartesian A) (z : ℂ) : Cartesian A :=
  (2*z) • turn R Q - (2*z^2) • turn R (turn R Q)

def residue (R Q D : Cartesian A) (z : ℂ) : Cartesian A :=
  D + z • turn R (D + (2:ℂ) • Q)

def recover (R : Cartesian A) (c z : ℂ) (E : Cartesian A) : Cartesian A :=
  E - z • turn R E + z^2 • (turn R (turn R E) + c • E)

theorem Normalized.solve (h : Normalized R c w) (Q D : Cartesian A) (z : ℂ) :
    scalarFactor c z • D + leading R Q z =
      recover R c z (residue R Q D z) -
       (z^3*w) • (radial R (D+(2:ℂ) • Q) + turn R (turn R (D+(2:ℂ) • Q))) := by
  rw [mul_smul,← h.turn_cube]
  simp only [scalarFactor,leading,recover,residue,map_add,map_smul]
  module

end Kpz.Yangian.Corrected.Symmetric.Rotation

