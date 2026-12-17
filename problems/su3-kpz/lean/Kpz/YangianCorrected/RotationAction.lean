import Kpz.YangianCorrected.RotationCost

/-!
# Change of the auxiliary spin under ordered products

The auxiliary spin changes by an additive amount, with the later
changes conjugated by the earlier operators. Conservation of the
total spin expresses the same change as a difference of two
physical observations.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Rotation

open Fundamental Fundamental.Braid PowerSeries Cartesian
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [Ring A] [Algebra ℂ A] {s : ℕ}

def act (U : Aˣ) : Module.End ℂ (Cartesian A) where
  toFun X i := (↑U⁻¹:A) * X i * (U:A)
  map_add' X Y := by funext i; simp [mul_add,add_mul]
  map_smul' c X := by funext i; simp

lemma act_one (X : Cartesian A) : act 1 X = X := by
  funext i
  simp [act]

lemma act_mul (U V : Aˣ) (X : Cartesian A) :
    act (U*V) X = act V (act U X) := by
  funext i
  simp [act,mul_assoc]

lemma act_turn (U : Aˣ) (R X : Cartesian A) :
    act U (turn R X) = turn (act U R) (act U X) := by
  funext i
  fin_cases i <;>
    simp [act,turn,cross,mul_assoc,sub_mul,mul_sub]

lemma act_leading (U : Aˣ) (R X : Cartesian A) (z : ℂ) :
    act U (leading R X z) = leading (act U R) (act U X) z := by
  simp only [leading,map_sub,map_smul,act_turn]

lemma act_fixed {Q : Cartesian A} {U : Aˣ} (h : ∀ i, Commute (Q i) (U:A)) :
    act U Q = Q := by
  funext i
  change (↑U⁻¹:A) * Q i * (U:A) = Q i
  rw [mul_assoc,(h i).eq,← mul_assoc,Units.inv_mul,one_mul]

def change (T : Cartesian A) (U : Aˣ) := T - act U T

lemma change_mul (T : Cartesian A) (U V : Aˣ) :
    change T (U*V) = change T V + act V (change T U) := by
  rw [change,change,change,act_mul,map_sub]
  abel

lemma change_quotient (T : Cartesian A) (U V : Aˣ) :
    change T (U * V⁻¹) = act V⁻¹ (change T U - change T V) := by
  rw [change,change,change,act_mul,map_sub,map_sub,map_sub,← act_mul V V⁻¹,
    mul_inv_cancel,act_one]
  abel

def Conserves (U : Aˣ) (T Q : Cartesian A) := act U (T+Q) = T+Q

lemma Conserves.transfer {U : Aˣ} {T Q : Cartesian A} (h : Conserves U T Q) :
    change T U = act U Q - Q := by
  rw [Conserves,map_add] at h
  unfold change
  exact sub_eq_sub_iff_add_eq_add.mpr (h.symm.trans (add_comm _ _))

lemma Conserves.swap {U : Aˣ} {T Q : Cartesian A} (h : Conserves U T Q) :
    Conserves U⁻¹ T Q := by
  rw [Conserves]
  conv_lhs => rw [← h,← act_mul,mul_inv_cancel,act_one]

lemma Conserves.compose {U V : Aˣ} {T Q S : Cartesian A} (hu : Conserves U T Q)
    (hv : Conserves V T S) (hq : act V Q = Q) (hs : act U S = S) :
    Conserves (V * U) T (Q + S) := by
  rw [Conserves,act_mul,add_comm Q,← add_assoc,map_add,show act V (T+S) = _ from hv,
    hq,add_assoc,add_comm S,← add_assoc,map_add,show act U (T+Q) = _ from hu,hs]

end Kpz.Yangian.Corrected.Symmetric.Rotation

