module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The two blocks of the Schur evolution

The orthogonal-polynomial basis splits into two families. Its
infinitesimal rotation and the two-by-two matrix of multiplication
by the circle parameter give a commutator equation in any real
star algebra. No finite truncation of the shift is involved.
-/

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped Topology

namespace Kpz.Profile.Schur

variable {A E : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]
  [Ring E] [Algebra ℝ E] [StarRing E] [StarModule ℝ E]

def bracket (X Y : E) := X*Y - Y*X

def flow (Z K : E) :=
  (1/2:ℝ) • (bracket (K*Z*K) Z - bracket (K*star Z*K) (star Z))

def response (J Z K : E) := J * bracket ((1/2:ℝ) • (K+1)) Z

abbrev Blocks (A : Type*) := Matrix (Fin 2) (Fin 2) A

def sign (A : Type*) [Ring A] : Blocks A := !![1,0;0,-1]

def flip (A : Type*) [Ring A] : Blocks A := !![0,1;1,0]

def shift (U B C : A) : Blocks A := !![U,C;-B,star U]

def diagonal (B C : A) : Blocks A := !![B,0;0,C]

def mixed (U B C : A) := (1/2:ℝ) • (B*U-U*C-star U*B+C*star U)

def rotation (U B C : A) : Blocks A :=
  let X := (1/2:ℝ) • (star U*star U-U*U)
  !![X,mixed U B C;mixed U B C,X]

omit [Algebra ℝ A] [StarModule ℝ A] in
lemma sign_star : star (sign A) = sign A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sign]

omit [Algebra ℝ A] [StarRing A] [StarModule ℝ A] in
lemma sign_square : sign A * sign A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sign,Matrix.mul_apply,Fin.sum_univ_two]

omit [Algebra ℝ A] [StarModule ℝ A] in
lemma shift_star {U B C : A} (hb : IsSelfAdjoint B) (hc : IsSelfAdjoint C) :
    star (shift U B C) = !![star U,-B;C,U] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shift,show star B = B from hb,show star C = C from hc]

lemma rotation_star {U B C : A} (hb : IsSelfAdjoint B) (hc : IsSelfAdjoint C) :
    star (rotation U B C) = -rotation U B C := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation,mixed,show star B = B from hb,show star C = C from hc,star_smul] <;> module

omit [StarModule ℝ A] in
theorem block_identity {U B C : A} (hb : IsSelfAdjoint B) (hc : IsSelfAdjoint C) :
    bracket (rotation U B C) (sign A) = flow (shift U B C) (sign A) := by
  rw [flow,shift_star hb hc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracket,sign,rotation,mixed,shift] <;> module

omit [StarModule ℝ A] in
theorem response_diagonal (U B C : A) :
    response (flip A) (shift U B C) (sign A) = diagonal B C := by
  have he : (1/2:ℝ) • (sign A+1) = !![(1:A),0;0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sign]
    module
  rw [response,he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bracket,flip,diagonal,shift]

omit [StarModule ℝ A] [StarModule ℝ E] in
theorem mapped_identity (φ : Blocks A →⋆ₐ[ℝ] E) {U B C : A}
    (hb : IsSelfAdjoint B) (hc : IsSelfAdjoint C) :
    bracket (φ (rotation U B C)) (φ (sign A)) = flow (φ (shift U B C)) (φ (sign A)) := by
  have h := congrArg φ (block_identity (U := U) hb hc)
  simpa only [flow,bracket,map_sub,map_mul,map_smul,map_star] using h

omit [StarModule ℝ A] [StarModule ℝ E] in
theorem mapped_response (φ : Blocks A →⋆ₐ[ℝ] E) (U B C : A) :
    response (φ (flip A)) (φ (shift U B C)) (φ (sign A)) = φ (diagonal B C) := by
  have h := congrArg φ (response_diagonal U B C)
  simpa only [response,bracket,map_sub,map_mul,map_smul,map_add,map_one] using h

def transport (φ : Blocks A →⋆ₐ[ℝ] E) {W : E} (hw : W ∈ unitary E) :
    Blocks A →⋆ₐ[ℝ] E :=
  (Unitary.conjStarAlgAut ℝ E ⟨W,hw⟩).toStarAlgHom.comp φ

variable {W Z J : E} {U B C : A} (φ : Blocks A →⋆ₐ[ℝ] E)

omit [StarModule ℝ A] [StarModule ℝ E] in
lemma transport_apply (hw : W ∈ unitary E) (X : Blocks A) :
    transport φ hw X = W * φ X * star W := rfl

omit [StarModule ℝ A] [StarModule ℝ E] in
lemma transport_eq (hw : W ∈ unitary E) {X : Blocks A} (hx : star W * Z * W = φ X) :
    transport φ hw X = Z := by
  rw [transport_apply,← hx,← mul_assoc,← mul_assoc,Unitary.mul_star_self_of_mem hw,
    one_mul,mul_assoc,Unitary.mul_star_self_of_mem hw,mul_one]

omit [StarModule ℝ A] [StarModule ℝ E] in
theorem transport_identity (hw : W ∈ unitary E) (hz : star W*Z*W = φ (shift U B C))
    (hb : IsSelfAdjoint B) (hc : IsSelfAdjoint C) :
    W * bracket (φ (rotation U B C)) (φ (sign A)) * star W =
      flow Z (W*φ (sign A)*star W) := by
  have h := mapped_identity (transport φ hw) (U := U) hb hc
  rw [transport_eq φ hw hz,transport_apply,transport_apply] at h
  refine Eq.trans ?_ h
  simp only [bracket,mul_sub,sub_mul]
  have hs := Unitary.star_mul_self_of_mem hw
  simp only [mul_assoc,← mul_assoc (star W) W,hs,one_mul]

omit [StarModule ℝ A] [StarModule ℝ E] in
theorem transport_response (hw : W ∈ unitary E)
    (hz : star W*Z*W = φ (shift U B C)) (hj : star W*J*W = φ (flip A)) :
    response J Z (W*φ (sign A)*star W) = W*φ (diagonal B C)*star W := by
  have h := mapped_response (transport φ hw) U B C
  rwa [transport_eq φ hw hz,transport_eq φ hw hj,transport_apply,transport_apply] at h

end Kpz.Profile.Schur
