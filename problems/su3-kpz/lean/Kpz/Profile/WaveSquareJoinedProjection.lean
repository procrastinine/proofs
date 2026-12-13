module

public import Kpz.Profile.WaveSquareConcatenate
public import Kpz.Profile.WaveSquareRotor

/-!
# An increment of the Cauchy projection

Gluing adds an edge on the right of the first multiplier and on the
left of the second. Using the inverse on the second axis lets a single
right multiplication describe either increment of the relative loop.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur Square.Cauchy Disk Symbol

variable {n : ℕ} {A B C D : Disk.Table n} {e o : Bool} {K₀ : Op Space}

def directed (A : Disk.Table n) (e o : Bool) :=
  if e then (edgeUnit A e o)⁻¹ else edgeUnit A e o

lemma directed_eq (ha : A.Factorization) (hb : B.Factorization)
    (h : Disk.Table.edge e o A = Disk.Table.edge e o B) :
    directed A e o = directed B e o := by
  have he : edgeUnit A e o = edgeUnit B e o := by
    apply Units.ext
    rw [edgeUnit_val ha,edgeUnit_val hb]
    apply congrArg applyMatrix
    apply ext_value
    intro x
    exact congrArg (fun F => Disk.Table.value F (coordinate e x)) h
  rw [directed,directed,he]

lemma directed_join (ha : A.Factorization) (hb : B.Factorization)
    (hc : C.Factorization) (he : Disk.Table.edge e o C =
      Disk.Table.appendEdge e (Disk.Table.edge e o A) (Disk.Table.edge e o B)) :
    directed C e o = directed A e o * directed B e o := by
  have h : edgeUnit C e o = if e then edgeUnit B e o * edgeUnit A e o
      else edgeUnit A e o * edgeUnit B e o := by
    apply Units.ext
    split <;> rw [edgeUnit_val hc,Units.val_mul,edgeUnit_val ha,edgeUnit_val hb,← map_mul] <;>
      apply congrArg applyMatrix <;> apply ext_value <;> intro x <;> rw [map_mul]
    · rename_i hu
      rw [Disk.Table.appendEdge,ite_eq_left hu] at he
      exact congrArg (fun F => Disk.Table.value F (coordinate e x)) he
    rename_i hu
    rw [Disk.Table.appendEdge,ite_eq_right hu] at he
    exact congrArg (fun F => Disk.Table.value F (coordinate e x)) he
  simp only [directed,h]
  split <;> simp only [_root_.mul_inv_rev]

lemma directed_loop (ha : A.Factorization) (e : Bool) :
    loopUnit A = directed A (!e) true * directed A e false := by
  cases e
  · rfl
  apply Units.ext
  change ↑(loopUnit A) = (↑(edgeUnit A false true * (edgeUnit A true false)⁻¹) :
    Colours n (Op Space))
  rw [loopUnit_val ha,wave_other ha,map_mul,Units.val_mul,edgeUnit_val ha,edgeUnit_inverse ha]

lemma directed_mul (ha : A.Factorization) (hb : B.Factorization)
    (hc : C.Factorization) (he : C = Disk.Table.concatenate e A B) :
    loopUnit C = loopUnit A * directed B e false := by
  subst C
  rw [directed_loop hc e,directed_loop ha e,directed_eq hc ha (Disk.Table.concat_out e A B),
    directed_join ha hb hc (Disk.Table.concat_along e false A B),mul_assoc]

lemma joined_projection (ha : A.Factorization) (hb : B.Factorization) (hc : C.Factorization)
    (he : C = Disk.Table.concatenate e A B) (K₀ : Op Space) :
    rotor K₀ A = (directed B e false : Colours n (Op Space)) * rotor K₀ C *
      (↑(directed B e false)⁻¹) := by
  have hw : loopUnit C * (directed B e false)⁻¹ = loopUnit A := by
    rw [directed_mul ha hb hc he,mul_inv_cancel_right]
  rw [rotor,rotor,← push,hw]

variable (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i))

include hk

lemma same_first (ha : A.Factorization) (hb : B.Factorization)
    (hp : Disk.Table.edge false false A = Disk.Table.edge false false B) :
    Outside (block n (hardy K₀)) (↑(loopUnit A) * ↑(loopUnit B)⁻¹) := by
  rw [directed_loop ha false,directed_loop hb false,directed_eq ha hb hp,
    _root_.mul_inv_rev,Units.val_mul,Units.val_mul,mul_assoc,Units.mul_inv_cancel_left]
  simp only [Bool.not_false,directed,ite_true,inv_inv]
  exact (edge_outside hk ha true).2.mul (edge_outside hk hb true).1

lemma same_second (ha : A.Factorization) (hb : B.Factorization)
    (hp : Disk.Table.edge true false A = Disk.Table.edge true false B) :
    Inside (block n (hardy K₀)) (↑(loopUnit A) * ↑(loopUnit B)⁻¹) := by
  rw [directed_loop ha true,directed_loop hb true,directed_eq ha hb hp,
    _root_.mul_inv_rev,Units.val_mul,Units.val_mul,mul_assoc,Units.mul_inv_cancel_left]
  exact (edge_inside hk ha true).1.mul (edge_inside hk hb true).2

lemma joined_difference (ha : A.Factorization) (hb : B.Factorization) (hc : C.Factorization)
    (hd : D.Factorization) (he : C = Disk.Table.concatenate e A B)
    (hp : Disk.Table.edge e false A = Disk.Table.edge e false D)
    (hq : Disk.Table.edge (!e) false B = Disk.Table.edge (!e) false D) :
    let X := directed B e false
    let F := rotor K₀ C
    let G := rotor K₀ D
    F-G = if e then -((1-F)*(1-↑X⁻¹)*G) else F*(1-↑X⁻¹)*(1-G) := by
  dsimp only
  have hw : (loopUnit C : Colours n (Op Space)) * ↑(directed B e false)⁻¹ =
      ↑(loopUnit A) := by
    rw [← Units.val_mul,directed_mul ha hb hc he,mul_inv_cancel_right]
  have hi : Disk.Table.edge (!e) false C = Disk.Table.edge (!e) false D := by
    rw [he,Disk.Table.concat_in,hq]
  cases e
  · apply bottom (same_second hk hc hd hi)
    rw [hw]
    exact same_first hk ha hd hp
  apply Cauchy.side (same_first hk hc hd hi)
  rw [hw]
  exact same_second hk ha hd hp

end Kpz.Profile.UniformColour.Certificate.Square.Circle
