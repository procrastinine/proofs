import Kpz.ThermalRegister.CutTrace
import Kpz.ThermalRegister.CutPatch
import Kpz.ThermalTransport.StackEnds
import Kpz.ThermalTransport.JointBlock
import Kpz.YangianEnergy.Transfer

/-!
# Products on two auxiliary registers

On disjoint physical supports the two end perturbations commute.
Their free Gibbs pairing can be computed by tracing out each
auxiliary register separately.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

lemma OnSite.block_comm {i j : Fin (n+1)} {X : Joint α d (n+1)} (hx : OnSite i X)
    (hij : i ≠ j) (a b : α) : (siteMU j).Comm (block a b X) := by
  intro u v
  have he := congrArg (block a b) (hx ((siteMU j).E u v) (fun c e => by
    rw [siteMU_E,siteMU_E,loc_comm hij.symm])).eq
  simpa [block_mul,block_site,Matrix.one_apply,ite_smul] using he

lemma OnSite.opposite {i j : Fin (n+1)} {X : Joint α d (n+1)} {Y : Joint γ d (n+1)}
    (hx : OnSite i X) (hy : OnSite j Y) (hij : i ≠ j) :
    Commute (eA2 γ X) (eB2 α Y) := by
  conv_rhs => rw [decompose Y]
  simp only [map_sum,map_mul,eB2_site]
  refine Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    Commute.mul_right ((hx.left γ) _ (hy.block_comm hij.symm a b)) ?_
  exact VB2_comm_eA2 (β := γ) X a b

variable [NeZero d] (η : Bond d) (i : Fin (n+1)) (X : Joint α d (n+1))
    (Y : Joint γ d (n+1)) (β : ℝ)

lemma ratio_first :
    ratio η i 0 (eA2 γ X) β l = eA2 γ (ratio η i 0 X β l) := by
  have hp (U : Joint α d (n+1)) :
      patch η i (eA2 γ U) l = eA2 γ (patch η i U l) := by
    rw [patch,patch,map_add,eA2_site]
  have hp₀ := hp 0
  rw [map_zero] at hp₀
  rw [ratio,ratio,hp₀,hp,weight_hom,weight_hom,map_mul]

lemma ratio_second :
    ratio η i 0 (eB2 α Y) β l = eB2 α (ratio η i 0 Y β l) := by
  have hp (U : Joint γ d (n+1)) :
      patch η i (eB2 α U) l = eB2 α (patch η i U l) := by
    rw [patch,patch,map_add,eB2_site]
  have hp₀ := hp 0
  rw [map_zero] at hp₀
  rw [ratio,ratio,hp₀,hp,weight_hom,weight_hom,map_mul]

variable [Nonempty α] [Nonempty γ]

lemma free_cross :
    connected (free η (α × γ) n) β (eA2 γ X) (eB2 α Y) =
      connected (η.HZ 0 (n+1)) β (ptrA X) (ptrA Y) := by
  have hx : ptrA (eA2 γ X) = ptrA X := by
    simpa only [map_one,Matrix.mul_one,Gate.ptrA_one'] using
      Periodic.double_trace X (1 : Joint γ d (n+1))
  have hy : ptrA (eB2 α Y) = ptrA Y := by
    simpa only [map_one,Matrix.one_mul,Gate.ptrA_one'] using
      Periodic.double_trace (1 : Joint α d (n+1)) Y
  rw [connected,connected,free,gibbs_joint,gibbs_joint,gibbs_joint,Periodic.double_trace,hx,hy]

end Auxiliary
end Kpz.ThermalTransport
