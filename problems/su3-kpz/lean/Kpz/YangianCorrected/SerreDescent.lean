import Kpz.YangianCorrected.FundamentalResolution

/-!
# Descent of the rank-one Serre identity to the intertwiner equation

A relation satisfied on both sides of a matrix gives a linear equation
for the defects. Separating its three powers of the spectral parameter
yields two compatibility conditions for the first unsolved coefficient.
Only the shifts zero, one and minus one are needed.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]


def applyPair (U V : Triple A) (X : A) := fun i => U i * X - X * V i

def relative (S U V R : Triple A) :=
  ⁅U e,U f⁆ * R h - R h * ⁅V e,V f⁆ -
    (U h * (U e * R f - R f * V e - (U f * R e - R e * V f)) -
      (U e * R f - R f * V e - (U f * R e - R e * V f)) * V h) -
    4 * ((S f * R e - R f * S e) * S h)

def sym (T R : Triple A) := ⁅T e,R f⁆ - ⁅T f,R e⁆

def top (T R : Triple A) :=
  ⁅⁅T e,T f⁆,R h⁆ - ⁅T h,sym T R⁆

def middle (T U V R : Triple A) :=
  (⁅T e,U f⁆ + ⁅U e,T f⁆) * R h - R h * (⁅T e,V f⁆ + ⁅V e,T f⁆) -
    (U h * sym T R - sym T R * V h) -
    ⁅T h,U e * R f - R f * V e - (U f * R e - R e * V f)⁆

variable {S t U V : Triple A} {X : A}

theorem relative_zero (hu : residual S U = 0) (hv : residual S V = 0)
    (hx : ∀ i, ⁅S i,X⁆ = 0) : relative S U V (applyPair U V X) = 0 := by
  unfold relative applyPair
  have ha := hx h
  have hb := hx e
  have hc := hx f
  unfold residual at hu hv
  linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring))
    hu * X - X * hv + 4 * S f * U e * ha - 4 * U f * S e * ha -
    4 * U f * hb * S h + 4 * hc * V e * S h

theorem relative_add (S t U V R : Triple A) :
    relative S (U+t) (V+t) R = relative S U V R + middle t U V R + top t R := by
  simp only [relative,middle,sym,top,Pi.add_apply,Ring.lie_def]
  noncomm_ring

theorem relative_sub (S t U V R : Triple A) :
    relative S (U-t) (V-t) R = relative S U V R - middle t U V R + top t R := by
  simp only [relative,middle,sym,top,Pi.sub_apply,Ring.lie_def]
  noncomm_ring

theorem relative_sum (S U V Y Z : Triple A) :
    relative S U V (Y+Z) = relative S U V Y + relative S U V Z := by
  simp only [relative, Pi.add_apply]
  noncomm_ring

theorem relative_diff (S U V Y Z : Triple A) :
    relative S U V (Y-Z) = relative S U V Y - relative S U V Z := by
  simp only [relative, Pi.sub_apply]
  noncomm_ring

theorem middle_sum (t U V Y Z : Triple A) :
    middle t U V (Y+Z) = middle t U V Y + middle t U V Z := by
  simp only [middle,sym,Pi.add_apply,Ring.lie_def]
  noncomm_ring

theorem middle_diff (t U V Y Z : Triple A) :
    middle t U V (Y-Z) = middle t U V Y - middle t U V Z := by
  simp only [middle,sym,Pi.sub_apply,Ring.lie_def]
  noncomm_ring

theorem top_sum (t Y Z : Triple A) :
    top t (Y+Z) = top t Y + top t Z := by
  simp only [top,sym,Pi.add_apply,Ring.lie_def]
  noncomm_ring

theorem top_diff (t Y Z : Triple A) :
    top t (Y-Z) = top t Y - top t Z := by
  simp only [top,sym,Pi.sub_apply,Ring.lie_def]
  noncomm_ring

theorem top_zero (ht : Spin t) (X : A) : top t (applyPair t t X) = 0 := by
  have he : sym t (applyPair t t X) = ⁅⁅t e,t f⁆,X⁆ := by
    simp only [sym,applyPair,Ring.lie_def]
    noncomm_ring
  simp only [top,he,ht.ef,applyPair,Ring.lie_def,sub_self]

end Fundamental
end Kpz.Yangian.Corrected
