import Kpz.ThermalCorrected.CurrentStrip
import Kpz.ThermalCurrent.VertexShiftFree

/-!
# Detaching a physical end site into the register

The extra site and its bond are absorbed into a possibly larger
register interaction. Each application shortens its physical
support by one site. This is exact for a general interaction,
including an interaction with many registers at once.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}
    {H J : M ι} {a m : ℕ} {ε : ℝ}

open Kpz.Rows.Finite

variable {X : Joint α d (n+1)} {b : Bool} {w : ℕ}

omit [Nonempty α] in
lemma atEnd (hX : InBall (endSite b n) 0 X) : OnSite (endSite b n) X := by
  intro Y hY
  apply commutes_site_blocks.mpr
  intro i j
  cases b
  · apply commute_separate (p:=1)
    · exact fun k hk => site_block (hX k (by simp only [endSite,Bool.false_eq_true,ite_false,offset];omega)) i j
    · intro k hk
      rwa [show k = endSite false n from Fin.ext (by simp only [endSite,Bool.false_eq_true,ite_false];omega)]
  · apply Commute.symm
    apply commute_separate (p:=n)
    · intro k hk
      rwa [show k = endSite true n from Fin.ext (by simp only [endSite,ite_true,Fin.val_last];omega)]
    · exact fun k hk => site_block (hX k (by simp only [endSite,ite_true,Fin.val_last,offset];omega)) i j

omit [Nonempty α] in
lemma smaller_end {X : Joint α d (n+2)}
    (hX : InBall (endSite b (n+1)) (w+1) X) :
    InBall (endSite b n) w ((addSite b (n+1)).symm X) := by
  intro j hj i k
  let y : Fin (n+2) := ⟨addStart b + j.val, by cases b <;> simp [addStart] <;> omega⟩
  have h₀ : (addSite b (n+1)) ((SU (Fin d × α) j).E i k) = (SU α y).E i k := by
    rw [SU_E,SU_E,← eB2_site,addSite_old,pad_site,padL_loc (oldFit b (n+1)) 0 j y rfl]
  refine (show Function.Injective (addSite (d:=d) (α:=α) b (n+1)) from
    (addSite b (n+1)).injective) ?_
  rw [map_mul,map_mul,h₀,StarAlgEquiv.apply_symm_apply]
  exact hX y (by
    cases b
    · simp only [endSite,offset,y,addStart,Bool.false_eq_true,ite_false] at hj ⊢
      omega
    · simp only [endSite,offset,y,addStart,ite_true,Fin.val_last] at hj ⊢
      omega) i k

omit [Nonempty α] in
lemma extra_site (η : Bond d) (b : Bool) (n : ℕ) :
    ‖eA2 α (extraTerm η b n)‖ ≤ ‖η.h‖ ∧
    InBall (endSite b n) w (eA2 α (extraTerm η b n)) := by
  have he := extraBound η b n
  constructor
  · exact (norm_eA2 α _).trans (he.bound.trans
      (NonUnitalStarAlgHom.norm_apply_le (extraPair d b).symm _))
  · intro j hj
    have hn : j ≠ endSite b n := by rintro rfl;simp [offset] at hj
    apply site_first
    intro i l
    rw [SU_E]
    exact (he.site _ (fun u v => by rw [siteMU_E,loc_comm hn])).eq

omit [Nonempty α] in
lemma end_step (η : Bond d) {X : Joint α d (n+2)} (hh : Xᴴ = X)
    (hX : InBall (endSite b (n+1)) (w+1) X) :
    ∃ Y : Joint (Fin d × α) d (n+1), Yᴴ = Y ∧ ‖Y‖ ≤ ‖η.h‖ + ‖X‖ ∧
      InBall (endSite b n) w Y ∧
      addSite b (n+1) (free η (Fin d × α) n + Y) = free η α (n+1) + X := by
  obtain ⟨he,hb⟩ := extra_site (α:=α) (w:=w) η b n
  refine ⟨eA2 α (extraTerm η b n) + (addSite b (n+1)).symm X,?_,?_,?_,?_⟩
  · rw [conjTranspose_add,← eA2_conjTranspose,(extraBound η b n).herm,
      ← star_eq_conjTranspose,← map_star,star_eq_conjTranspose,hh]
  · exact (norm_add_le _ _).trans (add_le_add he
      (NonUnitalStarAlgHom.norm_apply_le (addSite b (n+1)).symm _))
  · exact fun j hj => (SU _ j).comm_add (hb j hj) (smaller_end hX j hj)
  · rw [← add_assoc,map_add,addSite_free,StarAlgEquiv.apply_symm_apply]

omit [Nonempty α] in
lemma end_place (A : Two d) (i : Fin n) (j : Fin (n+1)) (hj : j.val = addStart b + i.val) :
    addSite b (n+1) (siteHom (Fin d × α) _ (place i A)) =
      siteHom α _ (place j A) := by
  rw [← eB2_site,addSite_old,pad_site,pad_place (oldFit b (n+1)) i j hj]

end Kpz.ThermalTransport.FiniteRow


