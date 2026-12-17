import Kpz.ThermalCurrent.VertexPair

/-!
# Dimension-independent operator bounds for Lie generators

Irreducibility makes the quadratic Casimir scalar, and the normalized
trace fixes that scalar. In particular an individual generator has
operator norm at most the square root of the trace coefficient times
the dimension of the Lie algebra.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open scoped MatrixOrder ComplexOrder

variable [Nonempty α] (A : Rep G α)

theorem generator_casimir :
    ∑ b, A.T b * A.T b = (((N:ℝ) * A.cT:ℝ):ℂ) • 1 := by
  have hc (a : Fin N) : (∑ b, A.T b * A.T b) * A.T a = A.T a * ∑ b, A.T b * A.T b := by
    symm
    rw [← sub_eq_zero,← ad_apply]
    simp only [map_sum,ad_mul]
    simp only [ad_apply,A.comm,Finset.sum_mul,Finset.mul_sum,
      smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul,Finset.sum_add_distrib]
    exact antisymm_contraction (G := G) a (fun b c => A.T b * A.T c)
  obtain ⟨z,hz⟩ := A.irred _ hc
  have hn := congrArg ntr hz
  simp only [ntr_sum,A.trace_orth,ite_true,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,ntr_smul,ntr_one,mul_one] at hn
  rw [hz,← hn,Complex.ofReal_mul,Complex.ofReal_natCast]

theorem generator_bound (b : Fin N) :
    ‖A.T b‖ ≤ Real.sqrt ((N:ℝ) * A.cT) := by
  have hp (a : Fin N) : 0 ≤ A.T a * A.T a := by
    simpa only [star_eq_conjTranspose,A.herm] using star_mul_self_nonneg (A.T a)
  have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (single_le_sum (f := fun a => A.T a * A.T a) (fun a _ => hp a) (mem_univ b)) (hp b)
  rw [generator_casimir, norm_smul, norm_one,mul_one,
    Complex.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (A.cT_nonneg b))] at h
  apply Real.le_sqrt_of_sq_le
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self, A.herm]
  exact h

end Kpz.ThermalCurrent
