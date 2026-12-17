import Kpz.ThermalState.FusionRowVector

/-!
# A transposition between two different rows and columns

After symmetrizing the rows this term equals its own negative.
The third corner of the rectangle converts a row exchange into a
column exchange through the mixed transposition.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d b m : ℕ} {ψ : Cfg d (b*m) → ℂ}

variable {p q : Fin (b*m)}

lemma same_row (he : p.divNat = q.divNat) (ψ : Cfg d (b*m) → ℂ) :
    inRows (relabel (swap p q) ψ) = inRows ψ := by
  unfold inRows
  rw [block_right (y:=fun i => i.divNat) (p:=p) (q:=q) he]
  simp [parityWeight]

lemma same_column (he : p.modNat = q.modNat) (hne : p ≠ q) (hb : b ≤ d) :
    relabel (swap p q) (columnWord hb) = -columnWord hb := by
  unfold columnWord
  rw [block_left (y:=fun i => i.modNat) (p:=p) (q:=q) he,parity_swap hne,
    neg_smul,one_smul]

lemma mixed_swap (hr : p.divNat ≠ q.divNat) (hc : p.modNat ≠ q.modNat) (hb : b ≤ d) :
    inRows (relabel (swap p q) (columnWord hb)) = 0 := by
  let u := (finProdFinEquiv : Fin b × Fin m ≃ Fin (b*m)) (p.divNat,q.modNat)
  have he : (u.divNat,u.modNat) = (p.divNat,q.modNat) :=
    finProdFinEquiv.symm_apply_apply _
  have hu : p.divNat = u.divNat := (congrArg Prod.fst he).symm
  have hv : q.modNat = u.modNat := (congrArg Prod.snd he).symm
  have hpu : p ≠ u := fun eq => hc ((congrArg (fun v => v.modNat) eq).trans hv.symm)
  have hqu : q ≠ u := fun eq => hr (hu.trans (congrArg (fun v => v.divNat) eq.symm))
  have hx : swap p u * swap p q = swap p q * swap q u := by
    rw [Equiv.swap_mul_eq_mul_swap,Equiv.swap_inv,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hpu.symm hqu.symm]
  have ht := same_row hu (relabel (swap p q) (columnWord hb))
  rw [← relabel_mul,hx,relabel_mul,same_column hv hqu hb,map_neg] at ht
  unfold inRows at ht ⊢
  rw [map_neg] at ht
  funext w
  have hh := congrFun ht w
  simp only [Pi.neg_apply] at hh
  change _ = (0:ℂ)
  linear_combination -hh / 2

lemma swap_formula (hb : b ≤ d) (p q : Fin (b*m)) :
    inRows (relabel (swap p q) (columnWord hb)) =
      ((if p.divNat = q.divNat then (1:ℂ) else 0) -
       (if p.modNat = q.modNat then 1 else 0) + (if p = q then 1 else 0)) •
        rowVector hb := by
  by_cases hp : p = q
  · subst q
    rw [same_row rfl]
    simp [rowVector]
  rw [ite_eq_right hp]
  by_cases hr : p.divNat = q.divNat
  · have hc : p.modNat ≠ q.modNat := fun he => hp
      ((finProdFinEquiv : Fin b × Fin m ≃ Fin (b*m)).symm.injective (Prod.ext hr he))
    rw [same_row hr]
    simp [hr,hc,rowVector]
  by_cases hc : p.modNat = q.modNat
  · rw [same_column hc hp hb]
    simp [hr,hc,inRows,rowVector]
  rw [mixed_swap hr hc]
  simp [hr,hc]

end Kpz.ThermalState.Fusion
