import Kpz.ThermalCurrent.LaxResponse

/-!
# The physical lower-bound input at all finite temperatures

The Sutherland relation determines the endpoint coefficient. For
permutation exchange and each exterior power this gives the mean
susceptibility with no additional multiplier.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Filter Topology Kpz.ThermalState.Block Kpz.ThermalTransport

variable [NeZero d] {η : Bond d} {β σ : ℝ}
  {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type} [∀ j, Fintype (ι j)]
  [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)] {F : LaxData S ι}
  {v y : Fin N → ℝ} {q : One d}


theorem response_of_sutherland (g : GibbsLimit η β) (he : η.h = toCfg S.h)
    (hv : S.V.act v ≠ 0) (hx : F.κX = 2)
    (h₁ : F.R1) (h₂ : F.R2) (h₅ : F.R5) (h₈ : F.R8) :
    g.PhysicalResponses (S.V.act v)
      (meanSusceptibility (susceptibility η (S.V.act v)) β) := by
  have hp : 0 < F.κX := by rw [hx]; norm_num
  have hy : v ≠ 0 := fun e => hv (by rw [e,S.V.act_zero])
  have ht := test_of_R2 hp.ne' h₂ h₈ v
  simpa only [weight,hx,div_self (by norm_num : (2:ℝ) ≠ 0),one_mul] using
    lax_responses g he hy ht hv hp.ne' h₁ h₂ h₅ h₈

theorem permutation_response (hd : 2 ≤ d) (hh : q.IsHermitian) (ht : trace q = 0)
    (hn : q ≠ 0) (β : ℝ) :
    (GibbsLimit.canonical (swapBond d) β).PhysicalResponses q
      (meanSusceptibility (susceptibility (swapBond d) q) β) := by
  obtain ⟨S,hS,hP,_⟩ := permutation_exists hd
  obtain ⟨v,rfl⟩ := Profile.Scatter.exists_site_charge hS hh ht
  have he : (swapBond d).h = toCfg S.h := by rw [hP,toCfg_swapM,swapBond_h]
  exact response_of_sutherland (F := permData S hS) _ he hn rfl (perm_R1 hS)
    (perm_R2 hS hP) (perm_R5 hS) (perm_R8 hS S.N_pos)

variable {n a : ℕ} [NeZero n]

omit [NeZero d] in
theorem exterior_response (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a+1 ≤ d)
    (hh : q.IsHermitian) (ht : trace q = 0) (hn : q ≠ 0) (β : ℝ) :
    (GibbsLimit.canonical (exteriorBond w (by omega)) β).PhysicalResponses (wedgeOf w q)
      (meanSusceptibility (susceptibility (exteriorBond w (by omega)) (wedgeOf w q)) β) := by
  have hd : 2 ≤ d := by omega
  obtain ⟨S,hS,_,_⟩ := permutation_exists hd
  obtain ⟨v,hv⟩ := Profile.Scatter.exists_site_charge hS hh ht
  have hv' : v ≠ 0 := fun h => hn (by rw [← hv,h,S.V.act_zero])
  let W := wedgeSetting w S.V hd ha had hS
  have hW : ∀ b, W.V.T b = wedgeOf w (S.V.T b) := fun b => rfl
  have he : (exteriorBond w (by omega)).h = toCfg W.h := rfl
  have eq : W.V.act v = wedgeOf w q := (wedge_act (S := W) S.V w hW v).trans (congrArg _ hv)
  rw [← eq]
  have : NeZero d := ⟨by omega⟩
  exact response_of_sutherland (F := wedgeData (S := W) S.V hd hS a) _ he
    (W.V.act_ne_zero W.cV_pos _ hv') rfl (wedge_R1 (S := W) S.V hd hS w hW)
    (wedge_R2 (S := W) S.V hd hS w hW rfl (by omega)) (wedge_R5 (S := W) S.V hd hS w hW ha had)
    (wedge_R8 (S := W) S.V hd hS w hW ha had)

end Kpz.ThermalCurrent
