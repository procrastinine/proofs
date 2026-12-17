import Kpz.ThermalCurrent.LaxWindows
import Kpz.ThermalRegister.SUBuffer
import Kpz.LaxFamily.Perm
import Kpz.LaxFamily.Wedge

/-!
# Thermal transport for defining and exterior-power spins

For both choices of the physical spin the auxiliary space is the
symmetric power of the defining representation. Its sector estimates
are independent of the exterior degree. The physical bond is used
in the local Yangian test and to choose a real basis.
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


open Kpz.ThermalRegister

omit [NeZero d] in
private theorem direction (S : Kpz.LaxFamily.Setting N d) :
    ∃ v : Fin N → ℝ, v ≠ 0 :=
  ⟨fun _ => 1,fun e => one_ne_zero (congrFun e ⟨0,S.N_pos⟩ : (1:ℝ) = 0)⟩

theorem defining_thermal (hS : IsDefiningSU S) (hP : S.h = swapM) :
    ThermalFamily (permData S hS) := by
  obtain ⟨x,hx⟩ := direction S
  obtain ⟨_,y,_,hdiag,hy⟩ := exists_conj_diag S.V hS.2.2 S.cV_pos.ne' S.V hx
  exact ⟨by show (2:ℝ) ≠ 0; norm_num,perm_R1 hS,perm_R3 hS,perm_R5 hS,
    ⟨y,hy,perm_R6 hS S.N_pos hP y hdiag⟩,perm_R8 hS S.N_pos,
    ⟨d,fun s _ => sym_dim S.two_le s,fun s _ => symmetric_criterion S.V S.two_le hS s⟩⟩

/-- Fundamental exchange, for every nonzero traceless Hermitian
observable, in the infinite chain obtained from the open Gibbs states. -/
theorem permutation_transport (hd : 2 ≤ d) (hh : q.IsHermitian) (ht : trace q = 0)
    (hn : q ≠ 0) (β : ℝ) :
    ThreeHalves (swapBond d) q β := by
  obtain ⟨S,hS,hP,h,_⟩ := permutation_exists hd
  obtain ⟨v,rfl⟩ := Profile.Scatter.exists_site_charge hS hh ht
  have he : (swapBond d).h = toCfg S.h := by rw [hP,toCfg_swapM,swapBond_h]
  have hv : v ≠ 0 := fun e => hn (by rw [e,S.V.act_zero])
  apply lax_transport he (defining_thermal hS hP) hv _ hn β
  change Test S.V S.h (2/2) (S.V.act v)
  rw [div_self (by norm_num : (2:ℝ) ≠ 0)]
  exact h v

variable {n a : ℕ} [NeZero n] {W : Kpz.LaxFamily.Setting N n}

omit [NeZero n] in
theorem exterior_thermal (D : Rep W.𝔤 (Fin d)) (hd : 2 ≤ d) (hD : IsDefiningRep D)
    (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a+1 ≤ d)
    (hV : ∀ b, W.V.T b = wedgeOf w (D.T b)) (hh : W.h = wedgeBond w) :
    ThermalFamily (wedgeData (S:=W) D hd hD a) := by
  obtain ⟨x,hx⟩ := direction W
  obtain ⟨_,y,_,hdiag,hy⟩ := exists_conj_diag D hD.2.2 (fundSetting W.𝔤 D hd).cV_pos.ne' W.V hx
  exact ⟨by show (2:ℝ) ≠ 0; norm_num,wedge_R1 D hd hD w hV,wedge_R3 D hd hD w hV,
    wedge_R5 D hd hD w hV ha had,⟨y,hy,wedge_R6 D hd hD w hV hh (by omega) y hdiag⟩,
    wedge_R8 D hd hD w hV ha had,⟨d,fun s _ => sym_dim hd s,
      fun s _ => symmetric_criterion D hd hD s⟩⟩

omit [NeZero d] in
/-- Every nontrivial exterior power, for the induced spin of any
nonzero traceless Hermitian generator on the defining space. -/
theorem exterior_transport (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a+1 ≤ d)
    (hh : q.IsHermitian) (ht : trace q = 0) (hn : q ≠ 0) (β : ℝ) :
    ThreeHalves (exteriorBond w (by omega)) (wedgeOf w q) β := by
  have hd : 2 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨S,hS,_,_⟩ := permutation_exists hd
  obtain ⟨v,hv⟩ := Profile.Scatter.exists_site_charge hS hh ht
  have hv' : v ≠ 0 := fun h => hn (by rw [← hv,h,S.V.act_zero])
  let W := wedgeSetting w S.V hd ha had hS
  have hW : ∀ b, W.V.T b = wedgeOf w (S.V.T b) := fun b => rfl
  have he : (exteriorBond w (by omega)).h = toCfg W.h := rfl
  have eq : W.V.act v = wedgeOf w q := (wedge_act (S := W) S.V w hW v).trans (congrArg _ hv)
  rw [← eq]
  have hf := exterior_thermal (W:=W) S.V hd hS w ha had hW rfl
  apply lax_transport he hf hv' _ (W.V.act_ne_zero W.cV_pos _ hv') β
  change Test W.V W.h (2/2) (W.V.act v)
  rw [div_self (by norm_num : (2:ℝ) ≠ 0)]
  exact exterior_test (S:=W) S.V w ha had hS hW rfl v

end Kpz.ThermalCurrent
