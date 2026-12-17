import Kpz.ThermalState.FusionBlockSum

/-!
# Alternation of the row word in each column

Replacing any letter by a smaller one repeats a letter in its
column. Hence the column sum kills all the raising terms.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d n b m : ℕ} {ψ : Cfg d n → ℂ}

def wordVector (y : Cfg d n) : Cfg d n → ℂ := fun w => if w = y then 1 else 0

lemma word_fixed {y : Cfg d n} {p q : Fin n} (he : y p = y q) :
    relabel (swap p q) (wordVector y) = wordVector y := by
  have h (w : Cfg d n) : w ∘ ⇑(swap p q) = y ↔ w = y := by
    constructor
    · intro e
      funext i
      have h₁ := congrFun e (swap p q i)
      rw [Function.comp_apply,Equiv.swap_apply_self,mem_blockPerms.mp (swap_mem he)] at h₁
      exact h₁
    · rintro rfl
      exact funext (mem_blockPerms.mp (swap_mem he))
  funext w
  simp only [relabel_apply,wordVector,h]

lemma loc_word (y : Cfg d n) (p : Fin n) (a e : Fin d) :
    loc p (eu a e) *ᵥ wordVector y =
    if y p = e then wordVector (Function.update y p a) else 0 := by
  funext w
  rw [eu_loc_mulVec]
  by_cases he : y p = e
  · rw [ite_eq_left he]
    by_cases ha : w p = a
    · have hh : Function.update w p e = y ↔ w = Function.update y p a := by
        constructor
        · intro hw
          rw [← hw,Function.update_idem,← ha,Function.update_eq_self]
        · intro hw
          rw [hw,Function.update_idem,← he,Function.update_eq_self]
      simp only [ha,ite_true,wordVector,hh]
    · have hw : w ≠ Function.update y p a := by
        intro hw
        exact ha (by rw [hw,Function.update_self])
      simp [ha,wordVector,hw]
  · rw [ite_eq_right he]
    simp [wordVector,Function.update_eq_iff,Ne.symm he]

lemma diagonal_word (y : Cfg d n) (a : Fin d) :
    Gfull d n a a *ᵥ wordVector y = ((fibre y a).card:ℂ) • wordVector y := by
  rw [Gfull,sum_mulVec']
  simp only [loc_word,← Finset.sum_filter]
  rw [show (univ.filter fun p => y p = a) = fibre y a from rfl]
  conv_rhs => rw [Nat.cast_smul_eq_nsmul,← Finset.sum_const]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_fibre.mp hp,Function.update_eq_self]

def columnWord (hb : b ≤ d) : Cfg d (b*m) → ℂ :=
  blockSum true (fun p => p.modNat) (wordVector (row hb))

lemma column_kill (hb : b ≤ d) (a e : Fin d) (ha : a < e) :
    Gfull d (b*m) a e *ᵥ columnWord hb = 0 := by
  rw [columnWord,block_unit,Gfull,sum_mulVec',map_sum]
  refine sum_eq_zero fun p _ => ?_
  rw [loc_word]
  split
  next he =>
    have hl : a.val < p.divNat.val := show a < row hb p from ha.trans_eq he.symm
    let r : Fin b := ⟨a.val,hl.trans p.divNat.isLt⟩
    let q : Fin (b*m) := finProdFinEquiv (r,p.modNat)
    have pair : (q.divNat,q.modNat) = (r,p.modNat) :=
      finProdFinEquiv.symm_apply_apply _
    have hr : row hb q = a :=
      Fin.ext (congrArg (fun x : Fin b × Fin m => x.1.val) pair)
    have hqp : q ≠ p := fun e' => ha.ne (hr.symm.trans (e' ▸ he))
    have hc : q.modNat = p.modNat := congrArg Prod.snd pair
    refine alternating_zero (y:=fun i => i.modNat) (p:=q) (q:=p) hc hqp (word_fixed ?_)
    rw [Function.update_self,Function.update_of_ne hqp,hr]
  next => exact map_zero _

end Kpz.ThermalState.Fusion
