import Kpz.ThermalCurrent.VertexShiftLinear
import Kpz.ThermalState.Bulk

/-!
# Cut translation on the image of a physical local observable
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


lemma eq_sites (f g : Obs d l →ₐ[ℂ] Obs d (n+1))
    (h : ∀ i : Fin l, ∀ X, f (loc i X) = g (loc i X)) (X : Obs d l) : f X = g X := by
  rw [← complete X,map_sum,map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_smul,map_smul]
  congr 1
  have hg := list_prod_loc (fun i => fL (v i)) univ.toList univ.nodup_toList
  simp only [Finset.mem_toList,mem_univ,ite_true] at hg
  rw [Fv,←hg,map_list_prod,map_list_prod,List.map_map,List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  exact h i _

lemma advance_pad (ho : k+l ≤ n) (X : Obs d l) :
    advance d n (padL d 0 (n+1) k l X) = padL d 0 (n+1) (k+1) l X := by
  let f := (advance d n).toStarAlgHom.toAlgHom.comp
    (Experiment.padStar (d:=d) (show k+l ≤ n+1 by omega) 0).toAlgHom
  let g := (Experiment.padStar (d:=d) (show k+1+l ≤ n+1 by omega) 0).toAlgHom
  change f X = g X
  refine eq_sites f g (fun i Z => ?_) X
  let p : Fin (n+1) := ⟨k+i,by omega⟩
  change advance d n (padL d 0 (n+1) k l (loc i Z)) =
    padL d 0 (n+1) (k+1) l (loc i Z)
  rw [padL_loc (show k+l ≤ n+1 by omega) 0 i p rfl,advance_local,
    padL_loc (show k+1+l ≤ n+1 by omega) 0 i (p+1)
      (by rw [advance_below p (by unfold p; simp; omega)]; unfold p; simp; omega)]

lemma advance_box (v : Loc d) : ∀ᶠ n in atTop,
    advance d (edges n) (inBox n 0 v) = inBox n 0 (translate 1 v) := by
  obtain ⟨r,hr⟩ := v.2
  filter_upwards [eventually_ge_atTop r] with n hn
  rw [box_shift,inBox,inBox,← pad_frame hr 0 (l:=n+1-r) (by omega),
    ← pad_frame hr (-1) (l:=n+1-r+1) (by omega),advance_pad (by unfold edges; omega)]

variable [Nonempty α]

lemma advance_physical (R : Gate α d) (v : Loc d) :
    ∀ᶠ n in atTop, nextCut R (physicalLeft R v) n =
      physicalLeft R (translate 1 v) n := by
  obtain ⟨r,hr⟩ := (physical_site (α:=Unit) v).support
  filter_upwards [hr,eventually_ge_atTop r,advance_box v] with n hn hn' he
  have hl : includeLeft R (n+2) (siteBox Unit n v) = eB2 Unit (physicalLeft R v n) := by
    rw [physicalLeft,includeLeft_apply,← turnBy_right,siteBox,siteBox,eA2_site,eB2_site]
  have hh := advance_left R (show n+2 ≤ edges n by unfold edges; omega) hn hn'
  rw [hl,advance_second,siteBox,advance_site,he,includeLeft_apply,
    eA2_site,← eB2_site (α:=Unit) (β:=α),turnBy_right,Gate.Uk_succ _ (show n+2 < edges n+1 from (cutIndex n).isLt),←turnBy_comp] at hh
  have hi : Function.Injective (eB2 Unit (d:=d) (r:=edges n+1) (β:=α)) := by
    intro A B hab
    exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [←norm_eB2_eq Unit,map_sub,hab,
      sub_self,norm_zero]))
  have hx := hi hh
  change _ = turnBy (R.Rg (cutIndex n)) (physicalLeft R (translate 1 v) n) at hx
  rw [nextCut,advanceCut,hx,turnBy_remove (R.Rg_unitary _).1]

end Auxiliary
end Kpz.ThermalTransport
