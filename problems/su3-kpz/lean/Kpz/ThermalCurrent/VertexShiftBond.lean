import Kpz.ThermalCurrent.VertexShiftPad
import Kpz.ThermalCurrent.VertexNorm

/-!
# Adding the bond to an extra site
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary


def extraPair (d : ℕ) (b : Bool) : PairM (Fin d) (Fin d) ≃⋆ₐ[ℂ] Obs d 2 :=
  reindexStarAlgEquiv ℂ ℂ (if b then (Equiv.prodComm _ _).trans (cfgEquiv d) else cfgEquiv d)

def extraPosition (b : Bool) (n : ℕ) := if b then n else 0

lemma extraPair_aux (b : Bool) (X : One d) :
    extraPair d b (auxHom _ _ X) = loc (if b then (1:Fin 2) else 0) X := by
  cases b
  · exact toCfg_kron_one X
  refine Eq.trans ?_ (toCfg_one_kron X)
  ext c c'
  change auxHom _ _ X (c 1,c 0) (c' 1,c' 0) =
    (1 ⊗ₖ X) (c 0,c 1) (c' 0,c' 1)
  rw [auxHom_apply,kronecker_apply,kronecker_apply,mul_comm]

lemma extraPair_site (b : Bool) (X : One d) :
    extraPair d b (siteHom _ _ X) = loc (if b then (0:Fin 2) else 1) X := by
  cases b
  · exact toCfg_one_kron X
  refine Eq.trans ?_ (toCfg_kron_one X)
  ext c c'
  change siteHom _ _ X (c 1,c 0) (c' 1,c' 0) =
    (X ⊗ₖ 1) (c 0,c 1) (c' 0,c' 1)
  rw [siteHom_apply,kronecker_apply,kronecker_apply,mul_comm]

lemma extraFit (b : Bool) (n : ℕ) : extraPosition b n + 2 ≤ n+2 := by
  cases b <;> simp [extraPosition]

lemma oldFit (b : Bool) (n : ℕ) : addStart b + n ≤ n+1 := by
  cases b <;> simp [addStart]
  omega

lemma addSite_bond (b : Bool) (n : ℕ) (X : PairM (Fin d) (Fin d)) :
    addSite b (n+1) (eA2 α (thA (endSite b n) X)) =
      siteHom α _ (padL d 0 (n+2) (extraPosition b n) 2 (extraPair d b X)) := by
  let F := ((addSite (α:=α) (d:=d) b (n+1)).toStarAlgHom.toAlgHom.comp
    (eA2 α)).comp (thA (endSite b n))
  let H := ((siteHom α _).comp (Experiment.padStar (d:=d) (extraFit b n) 0).toAlgHom).comp
    (extraPair d b).toStarAlgHom.toAlgHom
  refine algHom_ext_kron F H ?_ ?_ X
  · intro A
    change addSite _ _ (eA2 _ (thA _ (auxHom _ _ A))) =
      siteHom α _ (padL d 0 _ _ _ (extraPair d b (auxHom _ _ A)))
    rw [thA_aux,addSite_extra,extraPair_aux,padL_loc (extraFit b n) 0 _
      (endSite b (n+1)) (by cases b <;> simp [endSite,extraPosition])]
  · intro A
    change addSite _ _ (eA2 _ (thA _ (siteHom _ _ A))) =
      siteHom α _ (padL d 0 _ _ _ (extraPair d b (siteHom _ _ A)))
    let i : Fin (n+2) := ⟨addStart b + (endSite b n).val,by have := oldFit b (n+1); omega⟩
    rw [thA_site,eA2_site,←eB2_site,addSite_old,pad_site,extraPair_site,
      padL_loc (oldFit b (n+1)) 0 _ i rfl,padL_loc (extraFit b n) 0 _ i
        (by cases b <;> simp [i,endSite,extraPosition,addStart])]

def extraOp (η : Bond d) (b : Bool) := (extraPair d b).symm η.h

def extraTerm (η : Bond d) (b : Bool) (n : ℕ) := thA (endSite b n) (extraOp η b)

lemma extraBound (η : Bond d) (b : Bool) (n : ℕ) :
    Perturbation (endSite b n) (extraTerm η b n) ‖extraOp η b‖ where
  site := fun _ h => (commute_siteHom_thA (fun a c => h a c) _).symm
  herm := by
    rw [extraTerm,←thA_conjTranspose]
    exact congrArg (thA _) ((map_star _ _).symm.trans (congrArg _ η.herm))
  bound := norm_vertex _ _

end Auxiliary
end Kpz.ThermalTransport
