import Kpz.Ballistic.Commutant

/-!
# Register irreducibility from the leading interaction

For a sum of simple tensors the physical matrices can be separated
by taking individual register entries and using linear independence.
Thus only the common commutant of the register matrices remains.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
variable {τ : Matrix α α ℂ} {ι : Type} [Fintype ι]
    {A : ι → Matrix α α ℂ} {B : ι → One d}

omit [Nonempty α] [NeZero d] in
lemma Detects.affine (h : Detects τ X) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    Detects τ (c • X + z • 1) := by
  intro Y hy hh
  apply h Y hy
  have ht := (hh.sub_left ((Commute.one_left _).smul_left z)).smul_left c⁻¹
  rwa [add_sub_cancel_right,inv_smul_smul₀ hc] at ht

omit [Nonempty α] [NeZero d] in
lemma Detects.tensor (hb : LinearIndependent ℂ B)
    (ha : ∀ Z : Matrix α α ℂ, Commute Z τ → (∀ i, Z * A i = A i * Z) →
      ∃ z : ℂ, Z = z • 1) :
    Detects τ (∑ i, A i ⊗ₖ B i) := by
  intro Z hz hc
  refine ha Z hz fun i => ?_
  ext a b
  have he : ∑ j, ((Z * A j) a b - (A j * Z) a b) • B j = (0 : One d) := by
    ext x y
    have hh := hc.symm.eq
    rw [auxHom_apply,Finset.mul_sum,Finset.sum_mul] at hh
    simp only [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] at hh
    have hk := congrArg (fun X : Term α d => X (a,x) (b,y)) hh
    simp only [Matrix.sum_apply,kroneckerMap_apply] at hk
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,sub_mul,sum_sub_distrib,
      Matrix.zero_apply,hk,sub_self]
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hb) _ he i)

variable {N : ℕ} {𝔤 : LieAlg N}

omit [NeZero d] in
lemma physical_independent (V : Rep 𝔤 (Fin d)) (hv : V.cT ≠ 0) :
    LinearIndependent ℂ V.T := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have hh := congrArg (fun D => ntr (D * V.T i)) hf
  simp only [Finset.sum_mul,Matrix.smul_mul,ntr_sum,ntr_smul,V.trace_orth,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,Matrix.zero_mul] at hh
  have hz : ntr (0 : One d) = 0 := by simp [ntr]
  rw [hz] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast hv)

omit [Nonempty α] [NeZero d] in
theorem Detects.exchange (D : Rep 𝔤 α) (V : Rep 𝔤 (Fin d)) (hv : V.cT ≠ 0) :
    Detects τ (∑ i, D.T i ⊗ₖ V.T i) :=
  tensor (physical_independent V hv) (fun Z _ => D.irred Z)

end Kpz.Ballistic
