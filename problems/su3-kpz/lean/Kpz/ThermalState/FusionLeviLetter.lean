import Kpz.ThermalState.FusionLeviOrder
import Kpz.ThermalState.FusionSorted

/-!
# A canonical letter in each row and each alphabet

At an extremal coefficient of a vector killed by the raising operators
in each diagonal block, the row and the alphabet determine the letter.
A letter too small contradicts the rectangular relation with an earlier
row. Raising a letter too large gives the opposite contradiction.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d b m : ℕ} {ψ : Cfg d (b*m) → ℂ}

namespace Levi

variable {a : ℕ} {w : Cfg d (b*m)} {p q : Fin (b*m)}

def Highest (a : ℕ) (ψ : Cfg d (b*m) → ℂ) : Prop :=
  ∀ i j : Fin d, i < j → (j.val < a ∨ a ≤ i.val) → Gfull d (b*m) i j *ᵥ ψ = 0

variable {side : Bool}

lemma swap_same (he : w p = w q) : swapAction p q ψ w = ψ w := by
  apply congrArg ψ
  funext i
  by_cases hp : i = p
  · subst i
    simp [he]
  by_cases hq : i = q
  · subst i
    simp [he]
  simp [Equiv.swap_apply_of_ne_of_ne hp hq]

def Previous (a : ℕ) (side : Bool) (w : Cfg d (b*m)) (p : Fin (b*m)) : Prop :=
  ∀ q : Fin (b*m), level side q.divNat < level side p.divNat →
    Owns a side (w q) → (w q).val = offset a side + (level side q.divNat).val

lemma Maximal.lower (h : Maximal a ψ w) (hb : b ≤ d) (hw : OnPath ψ)
    (hp : Owns a side (w p)) (ih : Previous a side w p) :
    offset a side + (level side p.divNat).val ≤ (w p).val := by
  by_contra! hs
  have ha := hp.above
  let u : Fin b := ⟨(w p).val - offset a side, by omega⟩
  let r := level side u
  have hu : level side r = u := level_level _ _
  have hr : level side r < level side p.divNat := by
    rw [hu]
    exact show (w p).val - offset a side < (level side p.divNat).val by omega
  have hne : p.divNat ≠ r := fun he => hr.ne (congrArg _ he.symm)
  have he := congrFun (hw.relation hb hne) w
  simp only [rowSum,Pi.add_apply,Finset.sum_apply,Pi.zero_apply] at he
  classical
  have hs' (q : Fin (b*m)) (hq : q ∈ rowSlots m r) :
      swapAction p q ψ w = if Owns a side (w q) then ψ w else 0 := by
    have hq' := mem_rowSlots.mp hq
    have hq'' : level side q.divNat < level side p.divNat := hq'.symm ▸ hr
    split
    next ho =>
      have hv := ih q hq'' ho
      rw [hq',hu] at hv
      apply swap_same
      apply Fin.ext
      dsimp [u] at hv
      omega
    next ho => exact h.outside hp ho hq''
  rw [sum_congr rfl hs',← sum_filter,sum_const,nsmul_eq_mul,← one_add_mul] at he
  exact mul_ne_zero (by positivity) h.ne he


lemma Maximal.upper (h : Maximal a ψ w) (hb : b ≤ d) (hw : OnPath ψ)
    (hk : Highest a ψ) (hp : Owns a side (w p)) (ih : Previous a side w p) :
    (w p).val ≤ offset a side + (level side p.divNat).val := by
  by_contra! hs
  let i : Fin d := ⟨_,hs.trans (w p).isLt⟩
  have hi : i < w p := hs
  have he : i.val = offset a side + (level side p.divNat).val := rfl
  have ho := hp.between (i := i) (by omega) hi
  have hkill := hk i (w p) hi (by
    cases side <;> simp [Owns] at hp ho ⊢ <;> omega)
  let v := Function.update w p i
  let S := fibre v i
  have hsum : ∑ q ∈ S, ψ (Function.update v q (w p)) = 0 :=
    (matrix_unit _ _ _ _).symm.trans (congrFun hkill v)
  have heq (q : Fin (b*m)) (hq : q ∈ S) :
      ψ (Function.update v q (w p)) = if p.divNat = q.divNat then ψ w else 0 := by
    have hj (hne : q ≠ p) : w q = i := by
      have ht : v q = i := mem_fibre.mp hq
      rwa [show v q = w q from Function.update_of_ne hne _ _] at ht
    rw [show Function.update v q (w p) = _ from replace_swap w hj]
    split
    next e => exact congrFun (hw.symmetric hb p q e) w
    next e =>
      have ht := hj (fun hq => e (congrArg Fin.divNat hq.symm))
      have ht' : Owns a side (w q) := ht.symm ▸ ho
      apply h.inside hp ht' _ (ht.trans_lt hi)
      rcases lt_trichotomy (level side p.divNat) (level side q.divNat) with hl|hl|hl
      · exact hl
      · exact (e (by simpa only [level_level] using congrArg (level side) hl)).elim
      have hf := ih q hl ht'
      rw [ht,he] at hf
      omega
  have hpos : (S.filter fun q => p.divNat = q.divNat).Nonempty :=
    ⟨p,mem_filter.mpr ⟨mem_fibre.mpr (Function.update_self _ _ _),rfl⟩⟩
  rw [sum_congr rfl heq,← sum_filter,sum_const,nsmul_eq_mul] at hsum
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr hpos).ne') h.ne hsum

theorem Maximal.letter (h : Maximal a ψ w) (hb : b ≤ d) (hw : OnPath ψ)
    (hk : Highest a ψ) (hp : Owns a side (w p)) :
    (w p).val = offset a side + (level side p.divNat).val := by
  suffices ∀ n : ℕ, ∀ p : Fin (b*m), (level side p.divNat).val = n →
      Owns a side (w p) → (w p).val = offset a side + (level side p.divNat).val by
    exact this _ _ rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p he hp
    have ht : Previous a side w p := fun q hq => ih _ (show (level side q.divNat).val < n by rw [← he]; exact hq) q rfl
    exact Nat.le_antisymm (h.upper hb hw hk hp ht) (h.lower hb hw hp ht)

end Levi
end Kpz.ThermalState.Fusion
