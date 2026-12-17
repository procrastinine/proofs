import Kpz.ThermalState.FusionRowRelations

/-!
# Order of the two alphabets in a rectangular tensor

For the upper triangular operators in the two diagonal blocks of sizes
`a` and `d-a`, put the lower letters in increasing order and the upper
letters in decreasing order. A coefficient of maximal score in this
order vanishes after any exchange which strictly increases the score.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d b m : ℕ} {ψ : Cfg d (b*m) → ℂ}

namespace Levi

variable {a : ℕ} {w : Cfg d (b*m)} {p q : Fin (b*m)}

def key (a : ℕ) (i : Fin d) : ℤ :=
  if i.val < a then (i.val : ℤ) - d - 1 else (d : ℤ) + 1 - i.val

def score (a : ℕ) (w : Cfg d (b*m)) : ℤ :=
  ∑ p, (p.divNat.val : ℤ) * key a (w p)

lemma exchange {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → ℤ) (p q : ι) :
    (∑ j, x j * y (Equiv.swap p q j)) - ∑ j, x j * y j =
      (x q - x p) * (y p - y q) := by
  by_cases hp : p = q
  · subst q
    simp
  rw [← sum_sub_distrib]
  have he (j : ι) : x j * y (Equiv.swap p q j) - x j * y j =
      (if p = j then x p * (y q - y p) else 0) +
      (if q = j then x q * (y p - y q) else 0) := by
    by_cases hj : j = p
    · subst j
      simp [Ne.symm hp,mul_sub]
    by_cases hk : j = q
    · subst j
      simp [hp,mul_sub]
    simp [Ne.symm hj,Ne.symm hk,Equiv.swap_apply_of_ne_of_ne hj hk]
  rw [sum_congr rfl (fun j _ => he j),sum_add_distrib]
  simp
  ring

structure Maximal (a : ℕ) (ψ : Cfg d (b*m) → ℂ) (w : Cfg d (b*m)) : Prop where
  ne : ψ w ≠ 0
  best : ∀ v, ψ v ≠ 0 → score a v ≤ score a w

lemma maximal_exists (a : ℕ) (hn : ψ ≠ 0) : ∃ w, Maximal a ψ w := by
  classical
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hn
  obtain ⟨w,hw,he⟩ := exists_max_image (univ.filter fun w => ψ w ≠ 0) (score a)
    ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  exact ⟨w,(mem_filter.mp hw).2,fun u hu => he u (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩

lemma Maximal.swap (h : Maximal a ψ w)
    (hl : p.divNat < q.divNat) (hk : key a (w q) < key a (w p)) :
    ψ (w ∘ Equiv.swap p q) = 0 := by
  by_contra hn
  have hd : (0 : ℤ) < (q.divNat.val : ℤ) - p.divNat.val :=
    sub_pos.mpr (by exact_mod_cast (show p.divNat.val < q.divNat.val from hl))
  have he := mul_pos hd (sub_pos.mpr hk)
  rw [← exchange (fun p : Fin (b*m) => (p.divNat.val : ℤ)) (fun p => key a (w p)) p q] at he
  exact (sub_pos.mp he).not_ge (h.best _ hn)


/-- In the first alphabet read the rows downwards, in the second upwards. -/
def level (side : Bool) (r : Fin b) : Fin b := if side then r else r.rev

@[simp] lemma level_level (side : Bool) (r : Fin b) : level side (level side r) = r := by
  cases side <;> simp [level]

def offset (a : ℕ) (side : Bool) := if side then 0 else a

def Owns (a : ℕ) (side : Bool) (c : Fin d) : Prop :=
  if side then c.val < a else a ≤ c.val

variable {side : Bool}

lemma Owns.above {c : Fin d} (h : Owns a side c) : offset a side ≤ c.val := by
  cases side <;> simp_all [Owns,offset]

lemma Owns.between {c i : Fin d} (h : Owns a side c)
    (hl : offset a side ≤ i.val) (hi : i < c) : Owns a side i := by
  cases side <;> simp_all [Owns,offset] <;> omega

lemma Maximal.inside (h : Maximal a ψ w)
    (hp : Owns a side (w p)) (hq : Owns a side (w q))
    (hr : level side p.divNat < level side q.divNat) (hc : w q < w p) :
    ψ (w ∘ Equiv.swap p q) = 0 := by
  cases side
  · rw [Equiv.swap_comm]
    apply h.swap
    · simp [level,Fin.lt_def,Fin.val_rev] at hr ⊢
      omega
    · simp [Owns] at hp hq
      simp [key,not_lt.mpr hp,not_lt.mpr hq]
      omega
  · apply h.swap hr
    simp [Owns] at hp hq
    simp [key,hp,hq]
    omega

lemma Maximal.outside (h : Maximal a ψ w)
    (hp : Owns a side (w p)) (hq : ¬ Owns a side (w q))
    (hr : level side q.divNat < level side p.divNat) :
    ψ (w ∘ Equiv.swap p q) = 0 := by
  cases side
  · apply h.swap
    · simp [level,Fin.lt_def,Fin.val_rev] at hr ⊢
      omega
    · simp [Owns] at hp hq
      simp [key,not_lt.mpr hp,hq]
      omega
  · rw [Equiv.swap_comm]
    apply h.swap hr
    simp [Owns] at hp hq
    simp [key,hp,not_lt.mpr hq]
    omega

end Levi
end Kpz.ThermalState.Fusion
