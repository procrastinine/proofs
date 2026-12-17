import Kpz.Lax.Model

/-!
# The sorted coefficient of a site highest vector
-/

noncomputable section

open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


open Kpz.Lax Matrix

def fibre (w : Cfg d n) (a : Fin d) := Finset.univ.filter fun j => w j = a

lemma mem_fibre {w : Cfg d n} {a : Fin d} {j : Fin n} :
    j ∈ fibre w a ↔ w j = a := by simp [fibre]

structure SlotHighest (y : Cfg d n) (ψ : Cfg d n → ℂ) : Prop where
  sorted : Monotone y
  nonzero : ψ ≠ 0
  diag : ∀ a, Gfull d n a a *ᵥ ψ = ((fibre y a).card:ℂ) • ψ
  kill : ∀ a b, a < b → Gfull d n a b *ᵥ ψ = 0
  rows : ∀ p q, y p = y q → ∀ w : Cfg d n, ψ (w ∘ Equiv.swap p q) = ψ w

lemma matrix_unit (ψ : Cfg d n → ℂ) (a b : Fin d) (w : Cfg d n) :
    (Gfull d n a b *ᵥ ψ) w = ∑ j ∈ fibre w a, ψ (Function.update w j b) := by
  simp only [Gfull,sum_mulVec',Finset.sum_apply,eu_loc_mulVec,fibre,Finset.sum_filter]

variable {y : Cfg d n} {ψ : Cfg d n → ℂ}

lemma SlotHighest.count (h : SlotHighest y ψ) {w : Cfg d n} (hw : ψ w ≠ 0) (a : Fin d) :
    (fibre w a).card = (fibre y a).card := by
  have he := congrFun (h.diag a) w
  rw [matrix_unit,Pi.smul_apply,smul_eq_mul] at he
  have hs : (∑ j ∈ fibre w a, ψ (Function.update w j a)) =
      ∑ _ ∈ fibre w a, ψ w := by
    exact Finset.sum_congr rfl fun j hj => by
      rw [←mem_fibre.mp hj, Function.update_eq_self]
  rw [hs,Finset.sum_const,nsmul_eq_mul] at he
  exact_mod_cast (mul_right_cancel₀ hw he)

lemma SlotHighest.disagree (h : SlotHighest y ψ) {w : Cfg d n} (hw : ψ w ≠ 0)
    (p : Fin n) (hp : w p ≠ y p) :
    ∃ j, y j = w p ∧ w j ≠ y j := by
  by_contra! he
  have hs : fibre y (w p) ⊂ fibre w (w p) := by
    refine ⟨fun j hj => ?_,fun hx => hp (mem_fibre.mp
      (hx (mem_fibre.mpr (rfl : w p = w p)))).symm⟩
    exact mem_fibre.mpr ((he j (mem_fibre.mp hj)).trans (mem_fibre.mp hj))
  exact (Finset.card_lt_card hs).ne (h.count hw _).symm

lemma SlotHighest.last (h : SlotHighest y ψ) {w : Cfg d n} (hw : ψ w ≠ 0)
    (hne : w ≠ y) : ∃ p, w p < y p ∧ ∀ q, p < q → w q = y q := by
  let S := Finset.univ.filter fun j => w j ≠ y j
  have hn : S.Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let p := S.max' hn
  have hp : w p ≠ y p := (Finset.mem_filter.mp (Finset.max'_mem _ hn)).2
  obtain ⟨j,hj,hj'⟩ := h.disagree hw p hp
  have ht (q : Fin n) (hq : w q ≠ y q) : q ≤ p :=
    Finset.le_max' S q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩)
  exact ⟨p,lt_of_le_of_ne (hj.symm.trans_le (h.sorted (ht _ hj'))) hp,
    fun q hq => by_contra fun he => hq.not_ge (ht _ he)⟩

end Kpz.ThermalState.Fusion
