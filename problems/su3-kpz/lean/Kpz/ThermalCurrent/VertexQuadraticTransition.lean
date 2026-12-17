import Kpz.ThermalCurrent.VertexQuadraticTower
import Kpz.ThermalCurrent.VertexQuadraticGate
import Kpz.LaxChain.RowCoefficient

/-!
# Contracting an adjacent-level transition with the site spin

The resulting operator intertwines the joint Lie actions. Its
Hilbert–Schmidt norm, with trace normalized on its target, is
independent of the level and equals the square root of the
single-generator trace coefficient.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.ThermalRegister.Casimir
open Reduction PairSpectrum

namespace ShortRoot

variable {Z Z' Z'' : Stage G} {B : Rep G (Fin N)} {t : Matrix (Fin N) Unit ℂ}

variable {m l : ℕ} {A₀ : Rep G (Fin n)} {A₁ : Rep G (Fin m)} {A₂ : Rep G (Fin l)}
open scoped ComplexOrder

namespace Transition

variable (D : Transition A₀ A₁)

def contracted (V : Rep G (Fin d)) :=
  ∑ b, D.E b ⊗ₖ V.T b

theorem contraction (a : Fin N) :
    generators A₁ V a * D.contracted V = D.contracted V * generators A₀ V a := by
  rw [generators,generators,joint,joint,Matrix.add_mul,Matrix.mul_add]
  suffices h :
      (A₁.T a ⊗ₖ (1 : One d)) * D.contracted V -
          D.contracted V * (A₀.T a ⊗ₖ (1 : One d)) =
      -((1 ⊗ₖ V.T a) * D.contracted V - D.contracted V * (1 ⊗ₖ V.T a)) by
    linear_combination (norm := module) h
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [contracted,Matrix.sum_mul,Matrix.mul_sum,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,Matrix.sub_apply,Matrix.neg_apply,Matrix.sum_apply,
    kroneckerMap_apply,← Finset.sum_sub_distrib,← sub_mul,← mul_sub]
  simp only [← Matrix.sub_apply,D.vector,V.comm]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [G.f_anti23,Complex.ofReal_neg]
  ring

theorem contraction_star (a : Fin N) :
    generators A₀ V a * (D.contracted V)ᴴ = (D.contracted V)ᴴ * generators A₁ V a := by
  simpa only [Matrix.conjTranspose_mul,generators_herm] using
    congrArg Matrix.conjTranspose (D.contraction (V:=V) a).symm

theorem trR_contracted :
    trR (D.contracted V * (D.contracted V)ᴴ) = (V.cT:ℂ) • 1 := by
  simp only [contracted,conjTranspose_sum,conjTranspose_kronecker,V.herm,
    Matrix.sum_mul,Matrix.mul_sum,← mul_kronecker_mul,trR_sum,trR_kron,V.trace_orth,
    ite_smul,zero_smul,sum_ite_eq',mem_univ,ite_true,← Finset.smul_sum,D.norm]

theorem norm_contracted [NeZero m] : ntr (D.contracted V * (D.contracted V)ᴴ) = V.cT := by
  rw [← Kpz.LaxChain.ntr_trR,D.trR_contracted,ntr_smul,ntr_one,mul_one]

lemma nonzero [NeZero m] (hp : 0 < V.cT) : D.contracted V ≠ 0 := by
  intro he
  have h := D.norm_contracted (V:=V)
  rw [he,Matrix.zero_mul] at h
  have : (V.cT:ℂ) = 0 := by rw [← h]; simp [ntr]
  exact hp.ne' (Complex.ofReal_eq_zero.mp this)

theorem on_casimir [NeZero n] [NeZero m] [NeZero d] :
    ((((N:ℝ)*A₁.cT + N*V.cT:ℝ):ℂ) • 1 + (2:ℂ) • pairX A₁ V) * D.contracted V =
    D.contracted V * ((((N:ℝ)*A₀.cT + N*V.cT:ℝ):ℂ) • 1 + (2:ℂ) • pairX A₀ V) := by
  rw [← PowerPair.joint_squared,← PowerPair.joint_squared,Matrix.sum_mul,Matrix.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change generators A₁ V a * generators A₁ V a * _ =
    _ * (generators A₀ V a * generators A₀ V a)
  rw [Matrix.mul_assoc,D.contraction,← Matrix.mul_assoc,D.contraction,Matrix.mul_assoc]

end Transition
end ShortRoot
end Kpz.ThermalCurrent
