import Kpz.ThermalRegister.SpinFrameMean

/-!
# The commutator form of an invariant operator

For any operator on the combined register and site which commutes with
the total spin, the square of its commutator defines an equivariant form
on the register. On each sector this form is scalar.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep S.𝔤 α} {Sec : LaxData.Sectors A.T}

namespace Casimir

namespace Gradient

variable {Z : PairM α (Fin d)}

def form (Z : PairM α (Fin d)) : Module.End ℂ (Matrix α α ℂ) :=
  trRL ∘ₗ adM Z ∘ₗ adM Z ∘ₗ (auxHom α (Fin d)).toLinearMap

lemma form_apply (Z : PairM α (Fin d)) (Y : Matrix α α ℂ) :
    form Z Y = trR (adM Z (adM Z (auxHom α (Fin d) Y))) := rfl

lemma covariant (hz : ∀ b, Commute Z (siteL A b + siteR S.V b)) :
    Covariant A (form Z) := by
  intro b
  refine LinearMap.ext fun X => ?_
  let L := siteL A b + siteR S.V b
  have ht : auxHom α _ (adM (A.T b) X) = adM L (auxHom α _ X) := by
    change _ = adM (auxHom α (Fin d) (A.T b) + siteHom α _ (S.V.T b)) _
    rw [ad_apply,ad_apply,map_sub,map_mul,map_mul,add_mul,mul_add,aux_site_comm]
    abel
  have hu (W : PairM α (Fin d)) : adM Z (adM L W) = adM L (adM Z W) := by
    apply sub_eq_zero.mp
    rw [← ad_bracket,show adM Z L = 0 from sub_eq_zero.mpr (hz b).eq]
    simp [ad_apply]
  have hp (W : PairM α (Fin d)) : trR (adM L W) = adM (A.T b) (trR W) := by
    simp only [L,siteL,siteR,ad_apply,add_mul,mul_add,trR_sub,trR_add,
      trR_mul_kron,trR_kron_mul,trR_one_kron_comm]
    abel
  rw [LinearMap.comp_apply,LinearMap.comp_apply,form_apply,form_apply,ht,hu,hu,hp]

lemma form_norm [Nonempty α] [NeZero d] (hz : Zᴴ = Z) (Y : Matrix α α ℂ) :
    hn (adM Z (auxHom α (Fin d) Y))^2 = d * ip Y (form Z Y) := by
  rw [← ip_self,ip_ad hz,ip_aux,form_apply]

lemma sector_ip {i : Fin (Sec.k+1)} (Y : Matrix α α ℂ) (z : ℂ) :
    ip Y (z • Sec.P i Y) = z.re * hn (Sec.P i Y)^2 := by
  have hp : pairing Y (Sec.P i Y) = ((hn (Sec.P i Y)^2:ℝ):ℂ) := by
    rw [pairing,← trace_self_eq_hn_sq]
    exact ((Sec.selfadj i Y (Sec.P i Y)).trans (by rw [Sec.P_idem])).symm
  rw [ip,pairing_smul',hp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

lemma sector_norm [Nonempty α] [NeZero d] (hz : Zᴴ = Z) {i : Fin (Sec.k+1)} {z : ℂ}
    (hd : ∀ Y, form Z (Sec.P i Y) = z • Sec.P i Y) (Y : Matrix α α ℂ) :
    hn (adM Z (auxHom α _ (Sec.P i Y)))^2 = d * (z.re * hn (Sec.P i Y)^2) := by
  rw [form_norm hz,hd]
  simpa only [Sec.P_idem] using congrArg ((d:ℝ) * ·) (sector_ip (Sec:=Sec) (i:=i) (Sec.P i Y) z)

lemma decompose [Nonempty α] [NeZero d] (hz : Zᴴ = Z) {w : Fin (Sec.k+1) → ℂ}
    (hw : ∀ i Y, form Z (Sec.P i Y) = w i • Sec.P i Y) (Y : Matrix α α ℂ) :
    hn (adM Z (auxHom α _ Y))^2 = ∑ i, d * ((w i).re * hn (Sec.P i Y)^2) := by
  rw [form_norm hz]
  conv_lhs => rhs; rhs; arg 2; rw [← Sec.sum_apply Y]
  simp only [map_sum,hw,ip_sum',sector_ip,Finset.mul_sum]

end Gradient
end Casimir
end Kpz.ThermalRegister
