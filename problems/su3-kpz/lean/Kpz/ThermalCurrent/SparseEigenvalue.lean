import Kpz.ThermalCurrent.SparseComparison
import Kpz.ThermalCurrent.SpinCasimir
import Kpz.ThermalCurrent.FamilyGap
import Kpz.ThermalCurrent.VertexFamily

/-!
# The one-site spin eigenvalue

Conservation relates the spin left at a site to the spin received
by the register. The exact square of the unnormalized vertex then
bounds the loss strictly below two, even at zero rapidity.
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


theorem spin_balance [Nonempty α] {q : One d} {Q : Matrix α α ℂ} {z : ℂ}
    (hc : Commute R.R (auxHom α _ Q + siteHom α _ q))
    (h : ptrA (R.Rᴴ * auxHom α _ Q * R.R - auxHom α _ Q) = z • q) :
    ptrA (R.Rᴴ * siteHom α _ q * R.R) = (1-z) • q := by
  have he : R.Rᴴ * siteHom α _ q * R.R =
      siteHom α _ q - (R.Rᴴ * auxHom α _ Q * R.R - auxHom α _ Q) := by
    have e := congrArg (fun D => R.Rᴴ * D) hc.eq
    rw [← Matrix.mul_assoc,R.unit_left,Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_add,
      Matrix.add_mul] at e
    rw [eq_sub_of_add_eq' e.symm]
    abel
  have hq : ptrA (siteHom α _ q) = q := by
    rw [siteHom_apply]
    exact (trL_kron ..).trans (by rw [ntr_one,one_smul])
  rw [he,ptrA_sub',h,hq,sub_smul,one_smul]

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)



theorem lax_mode [Nonempty (ι s)] (b : Fin N) :
    ptrA ((laxGate F h₁ s hs u).Rᴴ * siteHom (ι s) _ (S.V.T b) * (laxGate F h₁ s hs u).R) =
      ((1 - spinFactor F s u:ℝ):ℂ) • S.V.T b := by
  rw [Complex.ofReal_sub,Complex.ofReal_one]
  apply spin_balance (lax_rotates F h₁ hs u b)
  simpa only [Rep.act_single,spinFactor] using vertex_single_spin F h₁ hs u (Pi.single b 1)

theorem lax_form :
    LocalForm S.V (coefficient F s) ((scale F s : ℂ) * Complex.I * F.c s)
      (laxGate F h₁ s hs 0).R := by
  unfold LocalForm
  rw [laxGate_R,LaxData.R,LaxData.L,vertex_Z]
  simp only [zero_pow (by decide : 2 ≠ 0),zero_add,Complex.ofReal_zero,zero_smul,
    smul_add,vertexCoupling,Finset.smul_sum,coefficient,scale,map_smul,
    smul_mul_assoc,smul_smul,Complex.ofReal_inv,mul_assoc]

theorem lax_skew : Turn.Valid (laxGate F h₁ s hs 0).R := by
  refine ⟨?_,(laxGate F h₁ s hs 0).unit_left⟩
  have he : (F.Z s)ᴴ = F.Z s := Zof_herm (F.aux s) _ _
  rw [laxGate_R,LaxData.R,LaxData.L]
  simp [he]

include h₁ hs in
theorem width_identity [NeZero d] [Nonempty (ι s)] :
    F.W s = F.κX^2 * (N:ℝ) * S.V.cT * (F.aux s).cT + (F.c s)^2 := by
  have hz : trR (F.X s) = 0 := trR_Xof (F.aux s)
  have hx : trR (F.X s * F.X s) = (S.V.cT : ℂ) • ∑ b, (F.aux s).T b * (F.aux s).T b :=
    trR_Xof_mul_sum (F.aux s) (F.aux s).T
  have e := congrArg (fun Y => ntr (trR Y)) (h₁ s hs).2
  simp only [LaxData.Z,Matrix.add_mul,Matrix.mul_add,smul_mul_smul_comm,
    Matrix.one_mul,trR_add,trR_smul,trR_one,hz,hx,smul_zero,add_zero,zero_add,
    generator_casimir,ntr_add,ntr_smul,ntr_one,mul_one] at e
  apply Complex.ofReal_injective
  push_cast at e ⊢
  rw [← e]
  ring

end Sparse
end Kpz.ThermalCurrent
