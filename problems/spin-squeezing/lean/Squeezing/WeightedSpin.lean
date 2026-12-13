module

public import Squeezing.WeightedEstimate
public import Squeezing.ProductCostProtocol
public import Squeezing.GraphEnergySharpXXZ

@[expose] public section

/-!
# Spin response from laboratory torque estimates
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}

open GraphCost (ideal ideal_symmetric ideal_charge axial_symmetric)
open GibbsSymmetry
open Complex (I)
variable {J a m : ℝ}

theorem charged_action (hσ : 0 ≤ σ) (hB : B.toLinearMap.IsSymmetric)
    (hc : Commute B (jz N))
    (hL : ProductEnergy.Charged (jz N) L m) (hi : Commute (exchange N J) L)
    (ht : ∀ x, rms (evolve (propagator (reference N J a + B) x) σ) (comm B L) ≤ C)
    (t : ℝ) :
    rms σ (difference (reference N J a + B) (ideal N a) t L) ≤ C * |t| := by
  have hn := (hL.perturb hc).neutral (axial_symmetric _)
  have hg : (reference N J a + B).toLinearMap.IsSymmetric := (reference_symmetric _ _ _).add hB
  have hq := (ProductCost.reference_commute N J a).add_left hc
  have he : comm (reference N J a + B) L = L*frequency N a m + comm B L := by
    rw [←hL.ideal a,←invariant_comm hi (ideal N a),←reference]
    change (reference N J a+B)*L-L*(reference N J a+B) =
      reference N J a*L-L*reference N J a+(B*L-L*B)
    rw [add_mul,mul_add,add_sub_add_comm]
  refine compare_action hσ hg (ideal_symmetric _ _) (frequency_symmetric _ _ _)
    (frequency_commute hq.symm _ _).symm (frequency_commute (ideal_charge N a).symm _ _).symm
    he (hL.ideal a) (frequency_commute hn _ _) ?_ t
  intro x
  rw [rms_translate hg]
  exact ht x

theorem cartesian (hσ : 0 ≤ σ) (hx : rms σ (torque B (jx N)) ≤ C)
    (hy : rms σ (torque B (jy N)) ≤ C) :
    rms σ (comm B (raising N)) ≤ 2*C ∧ rms σ (comm B (lowering N)) ≤ 2*C := by
  rw [torque,ProductEnergy.rms,prepared_smul hσ,Complex.norm_I,one_mul] at hx
  change rms σ (I • comm B (jy N)) ≤ C at hy
  change rms σ (ad B (raising N)) ≤ 2*C ∧ rms σ (ad B (lowering N)) ≤ 2*C
  rw [raising,lowering,map_add,map_sub,map_smul,two_mul]
  exact ⟨(prepared_add hσ).trans (add_le_add hx hy),(prepared_sub hσ).trans (add_le_add hx hy)⟩

theorem spin (hσ : 0 ≤ σ) (hB : B.toLinearMap.IsSymmetric) (hc : Commute B (jz N))
    (ht : ∀ x, let ρ := evolve (propagator (reference N J a + B) x) σ
      rms ρ (torque B (jx N)) ≤ C ∧ rms ρ (torque B (jy N)) ≤ C)
    (t : ℝ) :
    rms σ (difference (reference N J a + B) (ideal N a) t (jx N)) ≤ 2*C*|t| ∧
    rms σ (difference (reference N J a + B) (ideal N a) t (jy N)) ≤ 2*C*|t| := by
  have hg := rotational N J
  have hu := (HybridQuench.commute_scalar hg.y.symm I).symm
  have h x := cartesian (after_positive hσ _) (ht x).1 (ht x).2
  exact combine hσ
    (charged_action hσ hB hc (raising_charged _) (hg.x.add_right hu) (fun x => (h x).1) t)
    (charged_action hσ hB hc (lowering_charged _) (hg.x.sub_right hu) (fun x => (h x).2) t)

end Squeezing.WeightedTorque
