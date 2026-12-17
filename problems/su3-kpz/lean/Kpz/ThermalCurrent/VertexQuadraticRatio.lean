import Kpz.ThermalCurrent.VertexQuadraticTower

/-!
# The aspect ratio of a rectangular spin transition
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped MatrixOrder ComplexOrder

namespace Kpz.ThermalCurrent.ShortRoot

variable {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    {A : Rep G α} {B : Rep G β} {C : Rep G γ}


namespace Transition

variable (D : Transition A B)

lemma vector_star (a b : Fin N) : A.T a * (D.E b)ᴴ - (D.E b)ᴴ * B.T a =
    Complex.I • ∑ c, (G.f a b c:ℂ) • (D.E c)ᴴ := by
  have hm := congrArg Matrix.conjTranspose (D.vector a b)
  simp only [conjTranspose_sub,conjTranspose_mul,conjTranspose_smul,
    conjTranspose_sum,A.herm,B.herm,Complex.star_def,Complex.conj_I,
    Complex.conj_ofReal,neg_smul] at hm
  rw [← neg_sub,hm,neg_neg]

lemma right_commutes (a : Fin N) :
    (∑ b, (D.E b)ᴴ * D.E b) * A.T a = A.T a * (∑ b, (D.E b)ᴴ * D.E b) := by
  symm
  apply sub_eq_zero.mp
  have hh (b : Fin N) :
      A.T a * ((D.E b)ᴴ * D.E b) - (D.E b)ᴴ * D.E b * A.T a =
      (A.T a * (D.E b)ᴴ - (D.E b)ᴴ * B.T a) * D.E b +
        (D.E b)ᴴ * (B.T a * D.E b - D.E b * A.T a) := by
    simp only [Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel]
  rw [Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib]
  simp only [hh,D.vector_star,D.vector,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,
    Matrix.mul_sum,Finset.sum_add_distrib,Finset.smul_sum]
  apply add_eq_zero_iff_eq_neg.mpr
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [G.f_anti23,Complex.ofReal_neg,neg_smul,smul_neg]

lemma right_norm [Nonempty α] :
    ∑ a, (D.E a)ᴴ * D.E a =
      ((Fintype.card β : ℂ) / Fintype.card α) • (1 : Matrix α α ℂ) := by
  obtain ⟨z,hz⟩ := A.irred _ D.right_commutes
  have ht := congrArg Matrix.trace hz
  rw [trace_sum,trace_smul,trace_one,smul_eq_mul] at ht
  simp_rw [trace_mul_comm (D.E _)ᴴ] at ht
  rw [←trace_sum,D.norm,trace_one] at ht
  have hh : z = (Fintype.card β : ℂ) / Fintype.card α :=
    (eq_div_iff (by exact_mod_cast (Fintype.card_pos (α:=α)).ne')).mpr ht.symm
  rwa [←hh]

end Transition

end Kpz.ThermalCurrent.ShortRoot
