import Kpz.ThermalCorrected.ProductFlow
import Kpz.ThermalCorrected.NeutralRows
import Kpz.ThermalCorrected.PatternRegisters

/-!
# The field on an initial interval

To apply the equilibrium estimates to a product state, put the field on
the first site of each bond. On every initial interval the single missing
term belongs to its last site. A row confined to the interval preserves
the sum including this term.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing




variable {d n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
/-- An operator commutes with one-site operators outside its support. -/
theorem outside_loc [NeZero d] {F : Finset (Fin n)} {X : Joint α d n} (hX : OnSites F X) {j : Fin n} (hj : j ∉ F) (q : One d) : Commute X (siteHom α (Cfg d n) (loc j q)) := by
  exact hX.commute_physical fun k hk => comm_loc_of_ne (fun hh => hj (by exact hh ▸ hk)) q


open Kpz.ThermalState.Block
variable [NeZero d] {ψ : One d} {x : ℕ}

theorem field_before (hp : ψᴴ = ψ) (hx : 0 < x) (hn : x ≤ n+1) :
    energyBefore (fieldBond hp) n x + siteOp n (x-1) ψ =
      ∑ j : Fin (n+1), if j.val < x then loc j ψ else 0 := by
  have h₁ : energyBefore (fieldBond hp) n x =
      ∑ j : Fin (n+1), if j.val+1 < x then loc j ψ else 0 := by
    rw [energyBefore,bondEnergy,sum_filter,Fin.sum_univ_castSucc]
    simp only [Fin.val_last,Fin.val_castSucc,ite_eq_right (by omega : ¬n+1 < x),add_zero,field_bond]
  let i : Fin (n+1) := ⟨x-1,by omega⟩
  have h₂ : siteOp n (x-1) ψ = ∑ j : Fin (n+1), if i = j then loc j ψ else 0 := by
    rw [sum_ite_eq,ite_eq_left (mem_univ _),Kpz.ThermalTransport.FiniteRow.siteOp,dite_eq_left (by omega)]
  rw [h₁,h₂,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h : i = j ↔ x-1 = j.val := Fin.ext_iff
  simp only [h]
  split_ifs <;> first | omega | simp

theorem field_row (hp : ψᴴ = ψ) (hx : 0 < x) (hn : x ≤ n+1)
    {U : Joint α d (n+1)} (hu : U * Uᴴ = 1) (hs : OnSites (between (n+1) 0 x) U)
    (hc : Commute U (siteHom α _ (sumSpin ψ (n+1)))) :
    turnBy U (siteHom α _ (energyBefore (fieldBond hp) n x)) =
      siteHom α _ (energyBefore (fieldBond hp) n x) + siteHom α _ (siteOp n (x-1) ψ) -
      turnBy U (siteHom α _ (siteOp n (x-1) ψ)) := by
  have h : Commute U (siteHom α _ (sumSpin ψ (n+1) -
      (energyBefore (fieldBond hp) n x + siteOp n (x-1) ψ))) := by
    rw [field_before hp hx hn,sumSpin,← sum_sub_distrib,map_sum]
    refine Commute.sum_right _ _ _ fun j _ => ?_
    split
    · rw [sub_self,map_zero]
      exact Commute.zero_right _
    · rename_i hj
      rw [sub_zero]
      exact outside_loc hs (by rw [mem_between]; omega) _
  rw [map_sub] at h
  have h' := hc.sub_right h
  rw [sub_sub_cancel,map_add] at h'
  rw [eq_sub_iff_add_eq,← turnBy_add,turnBy,h'.eq,Matrix.mul_assoc,hu,Matrix.mul_one]

end Kpz.ThermalCorrected
