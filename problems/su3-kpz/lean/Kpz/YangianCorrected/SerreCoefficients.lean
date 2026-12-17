import Kpz.YangianCorrected.SerreDescent

/-!
# Three shifts suffice for coefficient compatibility

No infinite sum enters the recurrence. Four consecutive matrices are
enough for the descending Serre relation, and the first two unsolved
conditions depend only on the already solved coefficients.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]


structure ThreeShifts (S t U V : Triple A) : Prop where
  spin : Spin t
  left : residual S U = 0
  right : residual S V = 0
  left_add : residual S (U+t) = 0
  right_add : residual S (V+t) = 0
  left_sub : residual S (U-t) = 0
  right_sub : residual S (V-t) = 0

def solved (t U V : Triple A) (X Y : A) := applyPair t t X + applyPair U V Y

theorem plus_apply (t U V : Triple A) (X : A) :
    applyPair (U+t) (V+t) X = applyPair U V X + applyPair t t X := by
  ext i
  simp only [applyPair,Pi.add_apply]
  noncomm_ring

theorem minus_apply (t U V : Triple A) (X : A) :
    applyPair (U-t) (V-t) X = applyPair U V X - applyPair t t X := by
  ext i
  simp only [applyPair,Pi.sub_apply]
  noncomm_ring

variable [Algebra ℂ A] {S t U V : Triple A} {X Y Z W : A}

theorem ThreeShifts.separate (r : ThreeShifts S t U V) (hx : ∀ i, ⁅S i,X⁆ = 0) :
    top t (applyPair U V X) + middle t U V (applyPair t t X) = 0 ∧
    middle t U V (applyPair U V X) + relative S U V (applyPair t t X) = 0 := by
  have ha := relative_zero r.left_add r.right_add hx
  have hb := relative_zero r.left_sub r.right_sub hx
  have hc := relative_zero r.left r.right hx
  rw [relative_add,plus_apply,relative_sum,middle_sum,top_sum,top_zero r.spin,hc] at ha
  rw [relative_sub,minus_apply,relative_diff,middle_diff,top_diff,top_zero r.spin,hc] at hb
  constructor
  · apply twice_cancel
    simp only [two_mul,mul_zero]
    linear_combination (norm := abel) ha+hb
  · apply twice_cancel
    simp only [two_mul,mul_zero]
    linear_combination (norm := abel) ha-hb

theorem ThreeShifts.descent (r : ThreeShifts S t U V) (hy : ∀ i, ⁅S i,Y⁆ = 0)
    (hz : ∀ i, ⁅S i,Z⁆ = 0) (hw : ∀ i, ⁅S i,W⁆ = 0) (X : A) :
    top t (solved t U V X Y) + middle t U V (solved t U V Y Z) +
      relative S U V (solved t U V Z W) = 0 := by
  rw [solved,solved,solved,top_sum,middle_sum,relative_sum,top_zero r.spin,
    relative_zero r.left r.right hw]
  linear_combination (norm := abel) (r.separate hy).1 + (r.separate hz).2

theorem ThreeShifts.obstruction (r : ThreeShifts S t U V) (hy : ∀ i, ⁅S i,Y⁆ = 0)
    (hz : ∀ i, ⁅S i,Z⁆ = 0) (hw : ∀ i, ⁅S i,W⁆ = 0) (X : A)
    (hp : solved t U V Y Z = 0) (hs : solved t U V Z W = 0) :
    top t (solved t U V X Y) = 0 := by
  have h := r.descent hy hz hw X
  rw [hp,hs] at h
  simpa [middle,relative,sym] using h

theorem ThreeShifts.next (r : ThreeShifts S t U V) (hx : ∀ i, ⁅S i,X⁆ = 0)
    (hy : ∀ i, ⁅S i,Y⁆ = 0) (hz : ∀ i, ⁅S i,Z⁆ = 0)
    (hp : solved t U V Y Z = 0) :
    top t (solved t U V 0 X) + middle t U V (solved t U V X Y) = 0 := by
  have h := r.descent hx hy hz 0
  rw [hp] at h
  simpa [relative] using h

end Fundamental
end Kpz.Yangian.Corrected
