import Kpz.ThermalCorrected.KernelPair
import Kpz.ThermalCorrected.EndWeight

/-!
# The thermal state of a row

A row has an interaction of the register with the first sites. Its thermal
state satisfies the conditions used for the pairs of the transported spins,
with constants that do not depend on the size of the register.
-/

noncomputable section

open Finset Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian SpinMoment
open Kpz.Yangian.Corrected.Window
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n r s w : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d} {β B : ℝ}
  {Θ : Scale (Block.Z η β)}

/-- The bonds near the first site form an interval. -/
lemma nearH_window (η : Bond d) (hr : r ≤ n) :
    nearH η (0 : Fin (n+1)) r = windowH η n 0 (r+1) := by
  have h₁ : nearH η (0 : Fin (n+1)) r = ∑ a ∈ range r, η.bondF 0 (n+1) (a:ℤ) := by
    rw [nearH,bondEnergy,ballBonds,sum_filter]
    have h := Fin.sum_univ_eq_sum_range
      (fun j => if j+1 ≤ r then η.bondF 0 (n+1) (j:ℤ) else 0) n
    refine (sum_congr rfl fun j _ => ?_).trans (h.trans ?_)
    · refine if_congr ?_ rfl rfl
      simp only [Fin.val_zero]
      omega
    · rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [mem_filter,mem_range]
      omega
  rw [h₁,windowH,Nat.Ico_zero_eq_range,sum_range_succ',ite_eq_right (by omega),add_zero]
  refine sum_congr rfl fun a ha => ?_
  have ha' := mem_range.mp ha
  rw [ite_eq_left (by omega)]
  congr 1
  push_cast
  ring

lemma Pattern.near_spin {γ : Type} [Fintype γ] [DecidableEq γ] (P : Pattern S γ)
    (hS : ∀ i, η.Conserves (S i)) (hr : r ≤ n) (i : Fin 3) :
    Commute (nearH η (0 : Fin (n+1)) r) (spinOn S (n+1) 0 (r+1) i) := by
  have h := (P.realSpins n).window_spin (η:=η) 0 (r+1) i (hS i) (Nat.zero_le _) (by omega)
  change Commute _ (Q (spinAt S (n+1)) 0 (r+1) i) at h
  rwa [sum_spin,← nearH_window η hr] at h

namespace EndTerm

/-- Bound for the inverse of the total weight. -/
def weightCost (Θ : Scale (Block.Z η β)) (w : ℕ) (B : ℝ) : ℝ :=
  4*endPrice η (-β) w B/(law η β Θ).c

/-- Error of the state in which the end factor is computed near the end. -/
def stateError (Θ : Scale (Block.Z η β)) (w : ℕ) (B : ℝ) (s : ℕ) : ℝ :=
  ((law η β Θ).c+(law η β Θ).K)*(endPrice η (-β) w B*(1/2)^(2*s-1-w))*weightCost Θ w B

variable {X : Joint (SymIdx 2 s) d (n+1)}

theorem state (h : EndTerm (w+1) X B)
    (hS : ∀ i, Commute (nearH η (0 : Fin (n+1)) (2*s-1)) (spinOn S (n+1) 0 (2*s) i))
    (hX : ∀ i, Commute X (auxHom (SymIdx 2 s) (Cfg d (n+1)) (Symmetric.spin s i) +
      siteHom (SymIdx 2 s) (Cfg d (n+1)) (∑ j : Fin (n+1), loc j (S i))))
    (hs : w+1 ≤ 2*s) (hn : 2*s ≤ n) (hu : (law η β Θ).c/2 ≤ (law η β Θ).u (n+1))
    (hκ : (s:ℝ)^20*stateError Θ w B s ≤ 1) :
    EndState S Θ (Auxiliary.free η (SymIdx 2 s) n + X) (endFactor η β X (2*s-1)) (totalWeight Θ X)
      (stateError Θ w B s) (weightCost Θ w B) (2*endPrice η (-β) w B) := by
  have hc := (law η β Θ).cpos
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hp := endPrice_pos (η:=η) (t:=-β) (w:=w) B
  have hk : (Auxiliary.free η (SymIdx 2 s) n + X)ᴴ = Auxiliary.free η (SymIdx 2 s) n + X := by
    rw [conjTranspose_add,free_herm,h.herm]
  have hl : ‖totalWeight Θ X‖⁻¹ ≤ weightCost Θ w B := by
    have h₁ := h.total_lower (Θ:=Θ) (by omega : w ≤ n)
    have h₂ : (law η β Θ).c/(4*endPrice η (-β) w B) ≤ ‖totalWeight Θ X‖ := by
      refine le_trans ?_ h₁
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine (inv_anti₀ (by positivity) h₂).trans_eq ?_
    rw [inv_div]
    rfl
  have hT : 0 ≤ weightCost Θ w B := (inv_nonneg.mpr (norm_nonneg _)).trans hl
  refine ⟨fun A => ?_,gibbs_one _ _ hk,fun A => norm_gibbs_le _ A _ hk,?_,
    h.factor_norm (by omega),fun i => ?_,hl,?_,hκ⟩
  · refine (h.average (Θ:=Θ) (show w ≤ 2*s-1 by omega) (by omega) A).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  · have hf := h.factor_past (η:=η) (β:=β) (show w ≤ 2*s-1 by omega)
    rwa [show 2*s-1+1 = 2*s by omega] at hf
  · have hz : totalSpin S (n+1) s 0 (2*s) i = auxHom (SymIdx 2 s) (Cfg d (n+1)) (Symmetric.spin s i) +
        siteHom (SymIdx 2 s) (Cfg d (n+1)) (spinOn S (n+1) 0 (2*s) i) := rfl
    have hq : (∑ j : Fin (n+1), loc j (S i)) = spinOn S (n+1) 0 (n+1) i := by
      rw [SpinMoment.spinOn,Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range
        (fun x => if h : x < n+1 then loc ⟨x,h⟩ (S i) else 0) (n+1)]
      refine sum_congr rfl fun j _ => ?_
      rw [dite_eq_left j.isLt]
    refine factor_commute ?_ ?_
    · rw [hz]
      exact Commute.add_right (show Commute _ _ from (aux_site_comm _ _).symm) ((hS i).map (siteHom (SymIdx 2 s) (Cfg d (n+1))))
    · have he : totalSpin S (n+1) s 0 (2*s) i =
          (auxHom (SymIdx 2 s) (Cfg d (n+1)) (Symmetric.spin s i) +
            siteHom (SymIdx 2 s) (Cfg d (n+1)) (∑ j : Fin (n+1), loc j (S i))) -
          siteHom (SymIdx 2 s) (Cfg d (n+1)) (spinOn S (n+1) (2*s) (n+1) i) := by
        rw [hq,spinOn_split (Nat.zero_le (2*s)) (by omega : 2*s ≤ n+1),map_add,hz]
        abel
      rw [he]
      exact (hX i).sub_right (commute_past h.past
        ((spinOn_avoid (2*s) (n+1) i).mono fun _ h' => .inl (by omega)))
  · unfold stateError
    positivity

end EndTerm

end Kpz.ThermalTransport.FiniteRow
