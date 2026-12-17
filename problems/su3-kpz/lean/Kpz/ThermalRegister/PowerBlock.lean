import Kpz.ThermalRegister.PowerIsometry

/-!
# The representation on an irreducible summand

An orthonormal embedding of the summand realizes its action on a
standard coordinate space. Compression preserves the Lie brackets.
A matrix in the commutant extends by zero on the complement, so
irreducibility of the summand gives irreducibility after compression.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}

open Kpz.ThermalCurrent.Reduction

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {T : Fin N → Matrix ι ι ℂ} {P : Matrix ι ι ℂ}

variable {m : ℕ} {E : Matrix ι (Fin m) ℂ}

def restrictTo (T : Fin N → Matrix ι ι ℂ) (E : Matrix ι (Fin m) ℂ)
    (a : Fin N) := Eᴴ * T a * E

lemma restrictTo_herm (E : Matrix ι (Fin m) ℂ) (hh : ∀ a, (T a)ᴴ=T a) (a : Fin N) :
    (restrictTo T E a)ᴴ=restrictTo T E a := by
  rw [restrictTo,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    hh,Matrix.mul_assoc]

lemma restrictTo_left (D : Block T P) (he : Eᴴ*E=1) (hp : E*Eᴴ=P) (a : Fin N) :
    E * restrictTo T E a = T a * E := by
  have h : P * E = E := by rw [← hp,Matrix.mul_assoc,he,Matrix.mul_one]
  rw [restrictTo,← Matrix.mul_assoc,← Matrix.mul_assoc,hp,(D.inv a).eq,
    Matrix.mul_assoc,h]

lemma restrictTo_right (D : Block T P) (he : Eᴴ*E=1) (hp : E*Eᴴ=P) (a : Fin N) :
    restrictTo T E a * Eᴴ = Eᴴ * T a := by
  have h : Eᴴ*P = Eᴴ := by rw [← hp,← Matrix.mul_assoc,he,Matrix.one_mul]
  rw [restrictTo,Matrix.mul_assoc,hp,Matrix.mul_assoc,← (D.inv a).eq,
    ← Matrix.mul_assoc,h]

lemma restrictTo_irred (D : Block T P) (he : Eᴴ*E=1) (hp : E*Eᴴ=P) (M : One m)
    (hM : ∀ a, M * restrictTo T E a = restrictTo T E a * M) :
    ∃ z : ℂ, M = z • 1 := by
  have h (a : Fin N) : Commute (E*M*Eᴴ) (T a) := by
    change E*M*Eᴴ*T a=T a*(E*M*Eᴴ)
    rw [Matrix.mul_assoc,← restrictTo_right D he hp,← Matrix.mul_assoc,
      Matrix.mul_assoc E M,hM,← Matrix.mul_assoc E,restrictTo_left D he hp]
    simp only [Matrix.mul_assoc]
  obtain ⟨z,hz⟩ := D.scalar (E*M*Eᴴ) (by
    rw [← hp,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc E Eᴴ E,he,
      Matrix.mul_one]) (by
    rw [← hp,Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ E,he,Matrix.one_mul]) h
  have ht := congrArg (fun A => Eᴴ * A * E) hz
  refine ⟨z,?_⟩
  change Eᴴ * (E*M*Eᴴ) * E = Eᴴ * (z • P) * E at ht
  rw [← hp,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.one_mul,
    Matrix.mul_assoc,he,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,he,
    Matrix.one_mul,Matrix.smul_mul,he] at ht
  exact ht

lemma restrictTo_comm (D : Block T P) (he : Eᴴ*E=1) (hp : E*Eᴴ=P)
    (hc : HasBrackets G T) : HasBrackets G (restrictTo T E) := by
  intro a b
  have h (a b : Fin N) :
      restrictTo T E a * restrictTo T E b = Eᴴ * (T a * T b) * E := by
    conv_lhs => lhs; rw [restrictTo]
    rw [Matrix.mul_assoc,restrictTo_left D he hp]
    simp only [Matrix.mul_assoc]
  rw [h,h,← Matrix.sub_mul,← Matrix.mul_sub,hc,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,restrictTo]

theorem block_rep (D : Block T P) (he : Eᴴ*E=1) (hp : E*Eᴴ=P)
    (hh : ∀ a, (T a)ᴴ=T a) (hc : HasBrackets G T) :
    ∃ B : Rep G (Fin m), ∀ a, B.T a * Eᴴ = Eᴴ * T a := by
  have ht := restrictTo_comm D he hp hc
  obtain ⟨c,hn⟩ := trace_index ht (restrictTo_herm E hh)
  exact ⟨⟨_,restrictTo_herm E hh,ht,restrictTo_irred D he hp,c,hn⟩,
    restrictTo_right D he hp⟩

end Kpz.ThermalRegister.Casimir
