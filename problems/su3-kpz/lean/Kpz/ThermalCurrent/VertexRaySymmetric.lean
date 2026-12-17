import Kpz.ThermalCurrent.VertexRaySquare
import Kpz.ThermalCurrent.VertexRootTop

/-!
# Normalization at the highest constituent

The square of a highest column is symmetric. Normalizing its phase to
one fixes the additive constant in the derivative and gives the
interaction with exactly zero energy on the highest constituent.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Reduction

open scoped ComplexOrder


open PairSpectrum

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α] {B : Rep G α}
    {I J F : Type} [Fintype I] [Fintype J] [Fintype F] {R : RootBasis V I J}
    {H : I → Mat α} {E : J → Mat α} {P : PairSpectrum V B F}

variable {wt : F → I → ℝ} {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}
    {T : TensorSquare V F}

theorem symmetric_top (D : T.pair.HighestSectors R R.H R.E wt)
    (hx : R.HighestColumn ν x) :
    ∃ j, wt j = ν + ν ∧ T.ε j = 1 := by
  let Y := x ⊗ₖ x
  have hn : Y ≠ 0 := by
    obtain ⟨i,hi⟩ : ∃ i, x i () ≠ 0 := by
      by_contra! h
      exact hx.nonzero (Matrix.ext fun i _ => h i)
    intro he
    exact mul_ne_zero hi hi (congrArg (fun Z => Z (i,i) ((),())) he)
  have hs : swapM * Y = Y := by
    ext ⟨i,j⟩ ⟨_,_⟩
    rw [swapM_mul_apply]
    exact mul_comm _ _
  have ha (i : J) : joint (R.E i) (R.E i) * Y = 0 := by
    dsimp only [Y]
    rw [joint,Matrix.add_mul,← mul_kronecker_mul,← mul_kronecker_mul,
      hx.raised,zero_kronecker,kronecker_zero,zero_add]
  have hc (a : I) : joint (R.H a) (R.H a) * Y = ((ν + ν) a:ℂ) • Y := by
    dsimp only [Y]
    rw [joint,Matrix.add_mul,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,
      hx.cartan,smul_kronecker,kronecker_smul,Pi.add_apply,Complex.ofReal_add,add_smul]
  let X := Y * Yᴴ
  obtain ⟨j,hj⟩ : ∃ j, T.P j * X ≠ 0 := by
    by_contra! hh
    have he := congrArg (· * X) T.complete
    simp only [Finset.sum_mul,hh,sum_const_zero,one_mul] at he
    exact hn (Matrix.self_mul_conjTranspose_eq_zero.mp he.symm)
  refine ⟨j,?_,?_⟩
  · have hp (i : J) : joint (R.E i) (R.E i) * (T.pair.P j * X) = 0 := by
      rw [← mul_assoc,← (T.pair.joint_inv j (D.positive i)).eq,mul_assoc]
      dsimp only [X]
      rw [← Matrix.mul_assoc _ Y,ha,Matrix.zero_mul,mul_zero]
    ext a
    have hf := D.weight j _ (by rw [← mul_assoc,T.pair.idem]) hp a
    rw [← mul_assoc,← (T.pair.joint_inv j (D.cartan a)).eq,mul_assoc] at hf
    dsimp only [X] at hf
    rw [← Matrix.mul_assoc _ Y,hc,Matrix.smul_mul,mul_smul_comm] at hf
    exact Complex.ofReal_injective (smul_left_injective ℂ hj hf.symm)
  have hv : T.P j * swapM * X = T.P j * X := by
    dsimp only [X]
    rw [mul_assoc,← Matrix.mul_assoc _ Y,hs]
  rw [T.swap_right,smul_mul_assoc] at hv
  have he : (T.ε j:ℂ) = 1 := smul_left_injective ℂ hj (hv.trans (one_smul ℂ _).symm)
  exact_mod_cast he

end Reduction
end Kpz.ThermalCurrent
