import Kpz.ThermalPressure.LazyCellUniform
import Kpz.Profile.ScatterCrossBound
import Kpz.LaxChain.KappaBound

/-!
# Comparing site and register spin coordinates
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.RectangleModule
open Kpz.Yangian.Cells Kpz.Profile.Casimir Finset

variable {S : Kpz.LaxFamily.Setting n d} {a s m : ℕ} {q : One d}


lemma action_span (P : RectangleModule α d a s) (hS : IsDefiningSU S)
    (ha : a ≤ d) (ht : trace q = 0) :
    P.action q ∈ Submodule.span ℂ (Set.range (P.aux S hS ha).T) := by
  rw [hS.complete q ht,map_sum]
  exact Submodule.sum_mem _ fun b _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b))

lemma paired_span (P : RectangleModule α d a s) (hS : IsDefiningSU S) (ha : a < d) :
    Submodule.span ℂ (Set.range (spins P.chargeTensor)) =
      Submodule.span ℂ (Set.range (fun i => P.pairCharge (S.V.T i))) := by
  apply le_antisymm
  · intro Y hY
    obtain ⟨q,hq,rfl⟩ := probe_exists P.chargeTensor (P.chargeTensor_covariant ha 0).zero hY
    rw [P.chargeTensor_contract hq,hS.complete q hq,pairCharge,map_sum,map_sum,map_sum,
      ← Finset.sum_add_distrib]
    apply Submodule.sum_mem
    intro b _
    rw [map_smul,map_smul,map_smul,← smul_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact pair_mem P (hS.1 i)

lemma action_pair_le (P : RectangleModule α d a s) (ha : a ≤ d) (ht : trace q = 0) :
    normalizedHS (P.action q) ≤ normalizedHS (P.pairCharge q) := by
  have he : trR (P.pairCharge q) = P.action q := by
    rw [pairCharge,trR_add,auxHom_apply,siteHom_apply,trR_kron_one,trR_kron,
      ntr_eq_zero_of_trace _ (P.trace_action_zero ha ht),zero_smul,add_zero]
  apply le_of_sq_le_sq _ (normalizedHS_nonneg _)
  rw [← he,normalizedHS_sq,normalizedHS_sq]
  exact LaxChain.re_ntr_trR_le _


end HalfLine

end Kpz.ThermalPressure

