import Kpz.YangianCorrected.CoordinateSpin
import Kpz.Lax.Model
import Kpz.Yangian.Triangle

/-!
# Cartesian spin on the symmetric power of a doublet
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.Yangian Kpz.Yangian.Corrected
open Complex
namespace Kpz.Yangian.Corrected.Symmetric
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A] [Algebra ℂ A] {s : ℕ}

def generators (L : GlRel A 2 s) : Triple A
  | .e => L.g 0 1
  | .f => L.g 1 0
  | .h => L.g 0 0 - L.g 1 1

theorem generators_spin (L : GlRel A 2 s) : Spin (generators L) := by
  have he (a b c d) := L.comm a b c d
  constructor <;>
    simp only [generators,lie_sub,sub_lie] <;> simp [Ring.lie_def,he,two_mul] <;> abel

def spin (s : ℕ) : Cartesian (Mat (SymIdx 2 s)) :=
  cartesian (generators (symRep 2 s))

theorem vector (s : ℕ) : Cartesian.Vector (spin s) (spin s) :=
  (generators_spin _).coordinates

theorem spin_hermitian (s : ℕ) (a : Fin 3) : (spin s a)ᴴ = spin s a := by
  have h (i k : Fin 2) : (symG (s:=s) i k)ᴴ = symG k i := symRep_star i k
  fin_cases a <;> simp [spin,cartesian,axes,generators,symRep_g,h,sub_eq_neg_add,add_comm]

lemma cartesian_square (q : Triple A) :
    (4:ℂ) • (∑ a, cartesian q a * cartesian q a) =
      2 * (q .e * q .f + q .f * q .e) + q .h * q .h := by
  rw [Fin.sum_univ_three]
  have hd (x : A) : (-(I • x)) * (-(I • x)) = -(x*x) := by
    rw [neg_mul,mul_neg,neg_neg,smul_mul_assoc,mul_smul_comm,smul_smul,I_mul_I,neg_one_smul]
  simp only [cartesian,smul_mul_assoc,mul_smul_comm]
  simp only [axes,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,hd]
  simp only [two_mul,sub_mul,mul_sub,mul_add,add_mul]
  module

lemma generators_square (L : GlRel A 2 s) :
    2 * (L.g 0 1 * L.g 1 0 + L.g 1 0 * L.g 0 1) +
      (L.g 0 0 - L.g 1 1) * (L.g 0 0 - L.g 1 1) =
      ((s:ℂ)*((s:ℂ)+2)) • (1:A) := by
  have h₁ := L.quad 0 0
  have h₂ := L.quad 1 1
  have ht := L.tr
  simp only [Fin.sum_univ_two] at h₁ h₂ ht
  have he := congrArg (fun z => z*z) ht
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul] at he
  have hc := congrArg (fun X => ((s:ℂ)+(2:ℕ)-1) • X) ht
  rw [smul_add,← h₁,← h₂] at hc
  simp only [sub_mul,mul_sub,two_mul]
  linear_combination (norm := module) 2 • hc - he

theorem casimir (s : ℕ) : ∑ a, spin s a * spin s a =
    ((s:ℂ)*((s:ℂ)+2)/4) • (1 : Mat (SymIdx 2 s)) := by
  apply smul_right_injective (Mat (SymIdx 2 s)) (by norm_num : (4:ℂ) ≠ 0)
  dsimp only
  rw [spin,cartesian_square,smul_smul,show (4:ℂ)*((s:ℂ)*(s+2)/4)=s*(s+2) by ring]
  exact generators_square _

end Kpz.Yangian.Corrected.Symmetric
