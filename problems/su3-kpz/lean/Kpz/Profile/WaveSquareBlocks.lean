module

public import Kpz.Profile.WaveSchurBlock

/-!
# The linear term in the moving Schur basis

Write the evolution as a commutator with a linear function of its argument.
Subtracting two evolutions gives one commutator with the difference and
one with the limiting involution. In the latter, the off-diagonal part
is the sum of a skew term and two products of positive operators.
-/

@[expose] public section

noncomputable section

open Matrix

namespace Kpz.Profile.UniformColour.Certificate.Square

open Schur

variable {A B : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]
  [Ring B] [Algebra ℝ B] [StarRing B] [StarModule ℝ B]

def rotation (Z Y : B) : B := (1/2:ℝ) • (Z*Y*Z - star Z*Y*star Z)

omit [StarModule ℝ B] in
lemma flow_bracket (Z Y : B) : flow Z Y = bracket Y (rotation Z Y) := by
  simp only [flow,bracket,rotation,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_assoc]
  module

omit [StarModule ℝ B] in
lemma flow_sub (Z K X : B) :
    flow Z (K+X) - flow Z K = bracket X (rotation Z (K+X)) + bracket K (rotation Z X) := by
  have hh : rotation Z (K+X) = rotation Z K + rotation Z X := by
    simp only [rotation,mul_add,add_mul]
    module
  rw [flow_bracket,flow_bracket,hh]
  unfold bracket
  noncomm_ring

lemma rotation_skew (Z : B) {Y : B} (hy : IsSelfAdjoint Y) :
    star (rotation Z Y) = -rotation Z Y := by
  simp only [rotation,star_smul,star_trivial,star_sub,star_mul,star_star,hy.star_eq,mul_assoc]
  module

def off (X : A) : Blocks A := !![0,X;-X,0]
def error (D X : A) : Blocks A := !![D,X;-X,-D]

omit [StarModule ℝ A] [StarRing A] in
lemma split_error (D X : A) :
    error D X - (1/2:ℝ) • (error D X + sign A * error D X * sign A) = off X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [error,off,sign] <;> module

omit [Algebra ℝ A] [StarModule ℝ A] in
lemma sign_commutes (U : A) :
    sign A * Schur.diagonal U (star U) = Schur.diagonal U (star U) * sign A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sign,Schur.diagonal]

omit [Algebra ℝ A] [StarModule ℝ A] in
lemma diag_star (U V : A) : star (Schur.diagonal U V) = Schur.diagonal (star U) (star V) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Schur.diagonal]

omit [Algebra ℝ A] [StarModule ℝ A] in
lemma diag_product (U V : A) : star (Schur.diagonal U V) * Schur.diagonal U V = Schur.diagonal (star U * U) (star V * V) := by
  rw [diag_star]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Schur.diagonal]

omit [StarModule ℝ A] in
/-- The difference C−B is positive because the Schur coefficients decrease
with the index. Writing the two terms separately avoids a trace expansion. -/
lemma linear_block {U B C : A} (hb : IsSelfAdjoint B) (hc : IsSelfAdjoint C) (X : A) :
    let Y := off X
    let T := Schur.diagonal U (star U)
    let R := Schur.diagonal B C
    let S := Schur.diagonal (C-B) (C-B)
    bracket (sign A) (rotation (shift U B C) Y) =
      sign A * (T*Y*T-star T*Y*star T) - R*Y*S - S*Y*R := by
  dsimp only
  rw [rotation,shift_star hb hc,diag_star]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracket,sign,off,shift,Schur.diagonal,sub_mul,mul_sub,mul_assoc] <;> module

omit [StarModule ℝ A] [StarModule ℝ B] in
lemma mapped_block (φ : Blocks A →⋆ₐ[ℝ] B) {U V W : A}
    (hv : IsSelfAdjoint V) (hw : IsSelfAdjoint W) (X : A) :
    let K := φ (sign A)
    let Y := φ (off X)
    let T := φ (Schur.diagonal U (star U))
    let R := φ (Schur.diagonal V W)
    let S := φ (Schur.diagonal (W-V) (W-V))
    bracket K (rotation (φ (shift U V W)) Y) = K * (T*Y*T-star T*Y*star T) - R*Y*S - S*Y*R := by
  have h := congrArg φ (linear_block (U:=U) hv hw X)
  simpa only [bracket,rotation,map_sub,map_mul,map_smul,map_star] using h

end Kpz.Profile.UniformColour.Certificate.Square
