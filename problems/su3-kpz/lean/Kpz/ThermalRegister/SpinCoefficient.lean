import Kpz.ThermalRegister.SpinExpansion
import Kpz.ThermalCurrent.AdjointBlock

/-!
# Spin contraction of a scattered generator

Insert an arbitrary invariant weight before taking the partial trace.
The result is an adjoint vector in the register algebra, so
multiplicity freeness makes it a scalar multiple of the input spin.
In particular this applies with the mixed Casimir as weight.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

def weightedSpin (R : Gate α d) (W : PairM α (Fin d)) :
    One d →ₗ[ℂ] Matrix α α ℂ :=
  trRL ∘ₗ LinearMap.mulLeft ℂ W ∘ₗ push R ∘ₗ (siteHom α (Fin d)).toLinearMap

lemma weightedSpin_apply (R : Gate α d) (W : PairM α (Fin d)) (D : One d) :
    weightedSpin R W D = trR (W * push R (siteHom α (Fin d) D)) := rfl

variable {W : PairM α (Fin d)}

lemma spin_ad (hr : Rotates R A S.V)
    (hw : ∀ b, Commute W (siteL A b + siteR S.V b)) (b : Fin N) (D : One d) :
    weightedSpin R W (adM (S.V.T b) D) = adM (A.T b) (weightedSpin R W D) := by
  let L := siteL A b + siteR S.V b
  have ht : siteHom α _ (adM (S.V.T b) D) = adM L (siteHom α _ D) := by
    change _ = adM (auxHom α (Fin d) (A.T b) + siteHom α _ (S.V.T b)) _
    rw [ad_apply,ad_apply,map_sub,map_mul,map_mul,add_mul,mul_add,aux_site_comm]
    abel
  have hl : push R L = L := push_fix (hr b)
  have hu : adM L W = 0 := sub_eq_zero.mpr (hw b).symm.eq
  have hp (Z : PairM α (Fin d)) : trR (adM L Z) = adM (A.T b) (trR Z) := by
    simp only [L,siteL,siteR,ad_apply,add_mul,mul_add,trR_sub,trR_add,
      trR_mul_kron,trR_kron_mul,trR_one_kron_comm]
    abel
  rw [weightedSpin_apply,weightedSpin_apply,ht,push_ad,hl,← hp,ad_mul,hu,
    Matrix.zero_mul,zero_add]

theorem spin_coefficient (hr : Rotates R A S.V)
    (hw : ∀ b, Commute W (siteL A b + siteR S.V b))
    (Sec : LaxData.Sectors A.T) (ha : A.cT ≠ 0) :
    ∃ z : ℂ, ∀ b, trR (W * moved R S.V b) = z • A.T b := by
  let E := weightedSpin R W ∘ₗ S.V.lc ∘ₗ Covariant.coeff A
  have hE : Covariant A E := by
    intro b
    refine LinearMap.ext fun X => ?_
    have hh := Covariant.coeff_ad A (Pi.single b 1) X
    have hj := S.V.comm_act_lc (Pi.single b 1) (Covariant.coeff A X)
    simp only [Rep.act_single_smul,Complex.ofReal_one,one_smul] at hh hj
    change weightedSpin R W (S.V.lc (Covariant.coeff A (adM (A.T b) X))) =
      adM (A.T b) (weightedSpin R W (S.V.lc (Covariant.coeff A X)))
    rw [hh,← spin_ad hr hw,ad_apply,hj]
  obtain ⟨z,hz⟩ := hE.act Sec ha
  refine ⟨(A.cT:ℂ)⁻¹ * z, fun b => ?_⟩
  have h (v) : weightedSpin R W (S.V.act v) = ((A.cT:ℂ)⁻¹*z) • A.act v := by
    have hh := hz v
    simp only [E,LinearMap.comp_apply,A.act_eq_lc,Covariant.coeff_lc,map_smul] at hh
    rw [mul_smul,A.act_eq_lc,← hh,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha),
      S.V.act_eq_lc]
  simpa only [Rep.act_single_smul,Complex.ofReal_one,one_smul,weightedSpin_apply,
    moved,siteR,siteHom_apply] using h (Pi.single b 1)

theorem simple_coefficient (hr : Rotates R A S.V)
    (Sec : LaxData.Sectors A.T) (ha : A.cT ≠ 0) :
    ∃ z : ℂ, ∀ b, trR (moved R S.V b) = z • A.T b := by
  simpa only [Matrix.one_mul] using
    spin_coefficient (W:=1) hr (fun _ => Commute.one_left _) Sec ha

theorem mixed_coefficient (hr : Rotates R A S.V)
    (Sec : LaxData.Sectors A.T) (ha : A.cT ≠ 0) :
    ∃ z : ℂ, ∀ b, trR (Xof A * moved R S.V b) = z • A.T b :=
  spin_coefficient hr (fun b => Xof_comm_E A b) Sec ha

end Casimir

end Kpz.ThermalRegister
