import Kpz.ThermalState.FusionLeviLetter

/-!
# Complementary counts on opposite sides of the cut

The coefficient of a highest vector determines its weight. For a
rectangle of height `b`, row `r` can only contribute to weights `r`
and `a+b-1-r`, whose multiplicities must add up to its width.
Indices outside the alphabet are allowed with multiplicity zero.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d b m : ℕ} {ψ : Cfg d (b*m) → ℂ}

namespace Levi

variable {a : ℕ} {w : Cfg d (b*m)} {p q : Fin (b*m)}

def places (w : Cfg d (b*m)) (i : ℕ) := univ.filter fun p => (w p).val = i
def count (w : Cfg d (b*m)) (i : ℕ) := (places w i).card

@[simp] lemma mem_places {i : ℕ} : p ∈ places w i ↔ (w p).val = i := by
  simp [places]

lemma count_fin (w : Cfg d (b*m)) (i : Fin d) :
    count w i.val = (fibre w i).card := by
  unfold count
  congr 1

lemma count_zero {i : ℕ} (h : ∀ p, (w p).val ≠ i) : count w i = 0 := by
  simp [count,Finset.eq_empty_iff_forall_notMem,h]

lemma count_large {i : ℕ} (w : Cfg d (b*m)) (h : d ≤ i) : count w i = 0 :=
  count_zero fun p => ((w p).isLt.trans_le h).ne

structure Letters (a : ℕ) (w : Cfg d (b*m)) : Prop where
  low : ∀ p : Fin (b*m), (w p).val < a → (w p).val = p.divNat.val
  high : ∀ p : Fin (b*m), a ≤ (w p).val → (w p).val = a + (b-1-p.divNat.val)

lemma Maximal.letters (h : Maximal a ψ w) (hb : b ≤ d) (hw : OnPath ψ)
    (hk : Highest a ψ) : Letters a w := by
  constructor
  · intro p hp
    simpa [level,offset] using h.letter hb hw hk (p:=p) (side:=true) hp
  · intro p hp
    simpa [level,offset,Fin.val_rev,Nat.sub_sub,Nat.add_comm 1] using h.letter hb hw hk (p:=p) (side:=false) hp

lemma Letters.left {r : Fin b} (h : Letters a w) (hr : r.val < a) :
    places w r.val = (rowSlots m r).filter fun p => (w p).val < a := by
  ext p
  rw [mem_places,mem_filter,mem_rowSlots,Fin.ext_iff]
  constructor
  · intro he
    exact ⟨(h.low _ (he.trans_lt hr)).symm.trans he,he.trans_lt hr⟩
  · rintro ⟨he,hl⟩
    exact (h.low _ hl).trans he

lemma Letters.right (h : Letters a w) (r : Fin b) :
    places w (a+b-1-r.val) = (rowSlots m r).filter fun p => ¬(w p).val < a := by
  ext p
  rw [mem_places,mem_filter,mem_rowSlots,Fin.ext_iff]
  constructor
  · intro he
    have hj := h.high p (by omega)
    omega
  · rintro ⟨he,hl⟩
    have hj := h.high p (by omega)
    omega

lemma Letters.pair {r : Fin b} (h : Letters a w) (hr : r.val < a) :
    count w r.val + count w (a+b-1-r.val) = m := by
  rw [count,count,h.left hr,h.right,card_filter_add_card_filter_not,row_size]

lemma Letters.full (h : Letters a w) {r : Fin b} (hr : a ≤ r.val) :
    count w (a+b-1-r.val) = m := by
  rw [count,h.right,filter_eq_self.mpr, row_size]
  intro p hp hl
  have he := congrArg Fin.val (mem_rowSlots.mp hp)
  have hu := h.low p hl
  omega

lemma Letters.absent (h : Letters a w) {i : ℕ}
    (hi : (i < a ∧ b ≤ i) ∨ a+b ≤ i) : count w i = 0 := by
  apply count_zero
  intro p
  rcases lt_or_ge (w p).val a with he | he
  · have := h.low p he
    omega
  have := h.high p he
  omega

end Levi
end Kpz.ThermalState.Fusion
