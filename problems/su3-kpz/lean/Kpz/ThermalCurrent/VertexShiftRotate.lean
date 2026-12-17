import Kpz.ThermalCurrent.VertexShiftFree
import Kpz.ThermalRegister.CutSupport
import Kpz.ThermalCells.Rotation

/-!
# Transporting a local cut through one site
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


open Periodic

def advance (d n : ℕ) : Obs d (n+1) ≃⋆ₐ[ℂ] Obs d (n+1) :=
  reindexStarAlgEquiv ℂ ℂ (Periodic.rotate d (1:Fin (n+1)))

def advanceJoint (α : Type) [Fintype α] [DecidableEq α] (d n : ℕ) :
    Joint α d (n+1) ≃⋆ₐ[ℂ] Joint α d (n+1) :=
  reindexStarAlgEquiv ℂ ℂ
    (Equiv.prodCongr (Equiv.refl α) (Periodic.rotate d (1:Fin (n+1))))

lemma advance_local (i : Fin (n+1)) (A : One d) : advance d n (loc i A) = loc (i+1) A :=
  rotate_loc _ _ _

lemma advance_below (i : Fin (n+1)) (hi : i.val < n) : (i+1).val = i.val+1 := by
  have h : 1 < n+1 := by omega
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega)]

lemma advance_at {i j : Fin (n+1)} (he : i.val+1 = j.val) : i+1 = j :=
  Fin.ext ((advance_below _ (by omega)).trans he)

lemma advance_block (i j : α) (X : Joint α d (n+1)) :
    block i j (advanceJoint α d n X) = advance d n (block i j X) := rfl

lemma advance_thA (i : Fin (n+1)) (X : PairM α (Fin d)) :
    advanceJoint α d n (thA i X) = thA (i+1) X := by
  refine ext_blocks fun a b => ?_
  rw [advance_block]
  exact advance_local i (block a b X)

lemma advance_site (X : Obs d (n+1)) :
    advanceJoint α d n (siteHom α _ X) = siteHom α _ (advance d n X) := by
  refine ext_blocks fun a b => ?_
  rw [advance_block,block_site,block_site,map_smul]

lemma advance_away {i : Fin (n+1)} {X : Joint α d (n+1)}
    (h : (SU α i).Comm X) : (SU α (i+1)).Comm (advanceJoint α d n X) := by
  intro u v
  have he := congrArg (advanceJoint α d n) (h u v)
  simpa only [SU_E,map_mul,advance_site,advance_local] using he

lemma advance_away_inv {i : Fin (n+1)} {X : Joint α d (n+1)}
    (h : (SU α (i+1)).Comm X) : (SU α i).Comm ((advanceJoint α d n).symm X) := by
  intro u v
  refine (show Function.Injective (advanceJoint α d n) from (advanceJoint α d n).injective) ?_
  rw [map_mul,map_mul,SU_E,advance_site,advance_local,StarAlgEquiv.apply_symm_apply]
  exact h u v

lemma away_hom_eq {X : Obs d (n+1)} (hx : (siteMU (Fin.last n)).Comm X)
    (f g : Obs d (n+1) →ₐ[ℂ] Obs d (n+2))
    (he : ∀ i : Fin (n+1), i.val < n → ∀ Z, f (loc i Z) = g (loc i Z)) : f X = g X := by
  rw [← complete X,map_sum,map_sum]
  refine sum_congr rfl (fun v _ => ?_)
  rw [map_smul,map_smul]
  by_cases hz : cf v X = 0
  · rw [hz,zero_smul,zero_smul]
  congr 1
  have hg := list_prod_loc (fun i => fL (v i)) univ.toList univ.nodup_toList
  simp only [Finset.mem_toList,mem_univ,ite_true] at hg
  rw [Fv,← hg,map_list_prod,map_list_prod,List.map_map,List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  change f (loc i (fL (v i))) = g (loc i (fL (v i)))
  by_cases hi : i = Fin.last n
  · subst i
    have hv : v (Fin.last n) = 0 := Classical.byContradiction fun h => hz (cf_zero_site hx h)
    rw [hv,fL_zero,loc_one,map_one,map_one]
  exact he i (lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hi (Fin.ext h))) _

lemma advance_pads {X : Obs d (n+1)} (hx : (siteMU (Fin.last n)).Comm X) :
    padL d 0 (n+2) 0 (n+1) (advance d n X) = padL d 0 (n+2) 1 (n+1) X := by
  let f := ((Experiment.padStar (show 0+(n+1) ≤ n+2 by omega) 0).toAlgHom.comp
    (advance d n).toStarAlgHom.toAlgHom)
  let g := (Experiment.padStar (d:=d) (show 1+(n+1) ≤ n+2 by omega) 0).toAlgHom
  refine away_hom_eq hx f g fun i ht Z => ?_
  change padL d 0 (n+2) 0 (n+1) (advance d n (loc i Z)) = padL d 0 (n+2) 1 (n+1) (loc i Z)
  rw [advance_local,padL_loc (show 0+(n+1) ≤ n+2 by omega) 0 (i+1) i.succ
    (by rw [advance_below i ht];simp),padL_loc (show 1+(n+1) ≤ n+2 by omega) 0 i i.succ
    (by simp [add_comm])]

lemma advance_joint_pads {X : Joint α d (n+1)} (hx : (SU α (Fin.last n)).Comm X) :
    pad (n+2) 0 (advanceJoint α d n X) = pad (n+2) 1 X := by
  refine ext_blocks fun i j => ?_
  rw [block_pad,block_pad,advance_block,advance_pads (site_block hx i j)]

end Auxiliary
end Kpz.ThermalTransport
