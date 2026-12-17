import Kpz.ThermalCurrent.VertexSparse
import Kpz.ThermalCurrent.VertexCommute

/-!
# Replacing one physical spin by an adjoint multiplet

The map below acts on the physical matrix in a joint register and
site operator. It is the identity on the register, and replaces each
spin generator by the corresponding component of the observable.
Its norm is controlled independently of the size of the register
and the number of sites on which the observable is defined.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalTransport Kpz.Rows.Finite
namespace Sparse

open Turn
open scoped MatrixOrder ComplexOrder

variable {X : Fin N → Obs d n} {E : Finset (Fin n)} {M ε : ℝ}
  {H : Fin N → Matrix α α ℂ} {c : ℂ} {R : Gate α d}


abbrev Local (α : Type) (d : ℕ) := Matrix (α × Fin d) (α × Fin d) ℂ

def amplify (V : Rep G (Fin d)) (X : Fin N → Obs d n) :
    Local α d →ₗ[ℂ] Joint α d n where
  toFun Y := (V.cT:ℂ)⁻¹ • ∑ a, auxHom α _ (contract (V.T a) Y) * siteHom α _ (X a)
  map_add' Y Z := by simp only [map_add,Matrix.add_mul,sum_add_distrib,smul_add]
  map_smul' z Y := by
    simp only [map_smul,smul_mul_assoc,← Finset.smul_sum,RingHom.id_apply]
    rw [smul_comm]

theorem amplify_apply (V : Rep G (Fin d)) (X : Fin N → Obs d n) (Y : Local α d) :
    amplify V X Y = (V.cT:ℂ)⁻¹ • ∑ a,
      auxHom α _ (contract (V.T a) Y) * siteHom α _ (X a) := rfl

theorem amplify_left (V : Rep G (Fin d)) (X : Fin N → Obs d n) (Y : Local α d)
    (B : Matrix α α ℂ) :
    amplify V X (auxHom α _ B * Y) = auxHom α _ B * amplify V X Y := by
  simp only [amplify_apply,contract_left,map_mul,mul_smul_comm,Finset.mul_sum,Matrix.mul_assoc]

theorem amplify_right (V : Rep G (Fin d)) (X : Fin N → Obs d n) (Y : Local α d)
    (B : Matrix α α ℂ) :
    amplify V X (Y * auxHom α _ B) = amplify V X Y * auxHom α _ B := by
  simp only [amplify_apply,contract_right,map_mul,smul_mul_assoc,Finset.sum_mul,Matrix.mul_assoc,
    aux_site_comm B]

theorem amplify_site (hv : 0 < V.cT) (X : Fin N → Obs d n) (b : Fin N) :
    amplify V X (siteHom α _ (V.T b)) = siteHom α _ (X b) := by
  have h (a : Fin N) :
      contract (V.T a) (siteHom α _ (V.T b)) =
        (if a = b then (V.cT:ℂ) else 0) • (1 : Matrix α α ℂ) := by
    rw [contract_eq,← map_mul,siteHom_apply,trR_kron,V.trace_orth]
  have hp : (V.cT:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [amplify_apply,Finset.sum_eq_single b]
  · rw [h,ite_eq_left rfl,map_smul,map_one,smul_mul_assoc,Matrix.one_mul,inv_smul_smul₀ hp]
  · intro a _ ha
    rw [h,ite_eq_right ha,zero_smul,map_zero,Matrix.zero_mul]
  · simp

theorem amplify_trace (V : Rep G (Fin d)) (X : Fin N → Obs d n) (Y : Local α d) :
    ptrA (amplify V X Y) = (V.cT:ℂ)⁻¹ • ∑ a, ntr (V.T a * ptrA Y) • X a := by
  rw [amplify_apply,← ptrAL_apply,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [ptrAL_apply,auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  exact (trL_kron ..).trans (congrArg (· • X a) (contract_ntr _ _))

theorem amplify_mode (hv : 0 < V.cT) (X : Fin N → Obs d n) (b : Fin N)
    {Y : Local α d} {z : ℂ} (h : ptrA Y = z • V.T b) :
    ptrA (amplify V X Y) = z • X b := by
  have hp : (V.cT:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [amplify_trace,h]
  rw [Finset.sum_eq_single b]
  · rw [mul_smul_comm,ntr_smul,V.trace_orth,ite_eq_left rfl,mul_smul,smul_comm _ z,inv_smul_smul₀ hp]
  · intro a _ ha
    rw [mul_smul_comm,ntr_smul,V.trace_orth,ite_eq_right ha,mul_zero,zero_smul]
  · simp

def liftCost (V : Rep G (Fin d)) := ‖(V.cT:ℂ)⁻¹‖ * Turn.cost V

theorem liftCost_nonneg (V : Rep G (Fin d)) : 0 ≤ liftCost V :=
  mul_nonneg (norm_nonneg _) (Turn.cost_nonneg _)

variable [NeZero d]

theorem amplify_bound (hx : ∀ a, ‖X a‖ ≤ M) (V : Rep G (Fin d))
    (Y : Local α d) : ‖amplify V X Y‖ ≤ liftCost V * M * ‖Y‖ := by
  rw [amplify_apply,norm_smul,liftCost,mul_assoc,mul_assoc,Turn.cost,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun a _ => ?_) (norm_nonneg _)
  have h₁ : ‖contract (V.T a) Y‖ ≤ ‖V.T a‖ * ‖Y‖ := by
    have h := contract_norm (show (0 : One d) ≤ 1 from zero_le_one) ntr_one
      (siteHom α _ (V.T a) * Y)
    rw [contract_eq,map_one,Matrix.one_mul] at h
    exact h.trans ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right (norm_siteHom _ _) (norm_nonneg _)))
  exact (norm_mul_le ..).trans ((mul_le_mul
    ((norm_register _).trans h₁) ((norm_siteHom _ _).trans (hx a)) (norm_nonneg _)
    (by positivity)).trans_eq (by ring))

end Sparse
end Kpz.ThermalCurrent
