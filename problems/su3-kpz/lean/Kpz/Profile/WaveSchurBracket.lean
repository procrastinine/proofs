module

public import Kpz.Profile.WaveSchurBlock

/-!
# The derivative of the shift as a commutator
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Schur.HalfLine


section Algebra

variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A]

def crossDiff (U B C : A) := B*U-U*C-star U*B+C*star U

def twice (U B C : A) : Blocks A :=
  let X := star U*star U-U*U
  !![X,crossDiff U B C;crossDiff U B C,X]

theorem derivative_matrix (U B C : A) (hb : IsSelfAdjoint B) (hc : IsSelfAdjoint C)
    (h₁ : U*star U = 1-C*C) (h₂ : star U*U = 1-B*B)
    (h₃ : C*U = U*B) (h₄ : B*C = C*B) :
    bracket (shift U B C) (rotation U B C) =
      !![(B*U-U*C)*B, U*C*star U-(1-C*C)*B;
        star U*B*U-(1-B*B)*C, star ((B*U-U*C)*B)] := by
  have h₅ : star U*C = B*star U := by
    simpa [hb.star_eq,hc.star_eq] using congrArg star h₃
  have hex : rotation U B C = (1/2:ℝ) • twice U B C := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  let D := !![(B*U-U*C)*B, U*C*star U-(1-C*C)*B;
        star U*B*U-(1-B*B)*C, star ((B*U-U*C)*B)]
  have hm : bracket (shift U B C) (twice U B C) = D+D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D,bracket,shift,twice,crossDiff,hb.star_eq,hc.star_eq]
    · linear_combination (norm := noncomm_ring)
        h₁ * star U - star U * h₂ - h₄ * U + B * h₃ - h₃ * C - U * h₄
    · linear_combination (norm := noncomm_ring)
        -h₃ * U - star U * h₅ - h₁ * B - B * h₁ + h₄ * C + C * h₄
    · linear_combination (norm := noncomm_ring)
        h₅ * star U + U * h₃ - h₂ * C - C * h₂ - B * h₄ - h₄ * B
    · linear_combination (norm := noncomm_ring)
        -h₂ * U + U * h₁ + h₅ * B + star U * h₄ + h₄ * star U - C * h₅
  rw [hex,bracket,mul_smul_comm,smul_mul_assoc,← smul_sub,← bracket,hm]
  change (1/2:ℝ) • (D+D) = D
  module

end Algebra

end Kpz.Profile.Schur.HalfLine
