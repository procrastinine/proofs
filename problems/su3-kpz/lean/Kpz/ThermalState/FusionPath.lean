import Kpz.ThermalState.FusionMurphy
import Kpz.Profile.ScatterPrimitive

/-!
# Highest site vectors chosen by a rectangular path
-/

noncomputable section

open Kpz.Lax Matrix
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


open Equiv Kpz.Profile.Scatter

variable {y : Cfg d n} {ψ : Cfg d n → ℂ}

lemma exchange_rows (hy : Monotone y)
    (h : ∀ p q : Fin n, p.val+1 = q.val → y p = y q → swapAction p q ψ = ψ) :
    ∀ p q : Fin n, y p = y q → ∀ w : Cfg d n, ψ (w ∘ Equiv.swap p q) = ψ w := by
  have ht (k : ℕ) (p q : Fin n) (hk : q.val = p.val+k) (he : y p = y q)
      (w : Cfg d n) : ψ (w ∘ Equiv.swap p q) = ψ w := by
    induction k generalizing q w with
    | zero =>
      rw [show q = p from Fin.ext (by omega),Equiv.swap_self]
      rfl
    | succ k ih =>
      by_cases h₀ : k = 0
      · exact congrFun (h p q (by omega) he) w
      let r : Fin n := ⟨p.val+k,by omega⟩
      have hr : r.val = p.val+k := rfl
      have hpr : p < r := by omega
      have hrq : r < q := by omega
      have hs := le_antisymm (hy hrq.le) ((he ▸ hy hpr.le) : y q ≤ y r)
      have h₁ := h r q (by omega) hs
      rw [Equiv.swap_comm p q,← Equiv.swap_mul_swap_mul_swap hpr.ne (hpr.trans hrq).ne]
      exact (congrFun h₁ (w ∘ Equiv.swap r q ∘ Equiv.swap p r)).trans
        ((ih r hr (he.trans hs.symm) (w ∘ Equiv.swap r q)).trans (congrFun h₁ w))
  intro p q he w
  rcases le_total p q with hp|hp
  · exact ht (q.val-p.val) p q (by omega) he w
  · rw [Equiv.swap_comm]
    exact ht (p.val-q.val) q p (by omega) he.symm w

variable {b m : ℕ}

def row (hb : b ≤ d) (p : Fin (b*m)) : Fin d := Fin.castLE hb p.divNat

def content (p : Fin (b*m)) := (p.modNat.val:ℝ) - p.divNat.val

lemma row_mono (hb : b ≤ d) : Monotone (row (m:=m) hb) :=
  fun _ _ h => Nat.div_le_div_right h

lemma content_increment {hb : b ≤ d} {p q : Fin (b*m)}
    (hp : p.val+1 = q.val) (h : row hb p = row hb q) :
    content q = content p + 1 := by
  have he : p.val/m = q.val/m := congrArg Fin.val h
  have hm : p.val%m+1 = q.val%m := by
    have hf := Nat.mod_add_div p.val m
    rw [he] at hf
    have hg := Nat.mod_add_div q.val m
    omega
  change (↑(q.val%m):ℝ) - ↑(q.val/m) = ↑(p.val%m) - ↑(p.val/m) + 1
  rw [←hm,he,Nat.cast_add,Nat.cast_one]
  ring

lemma row_card (hb : b ≤ d) (a : Fin d) :
    (fibre (row (m:=m) hb) a).card = if a.val < b then m else 0 := by
  rw [show (fibre (row (m:=m) hb) a).card = ∑ p : Fin (b*m), if row hb p = a then 1 else 0 by
    rw [Finset.sum_boole];rfl]
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin b × Fin m ≃ Fin (b*m)),
    Fintype.sum_prod_type]
  have hr (r : Fin b) (j : Fin m) :
      row hb (finProdFinEquiv (r,j)) = Fin.castLE hb r :=
    congrArg (fun p : Fin b × Fin m => Fin.castLE hb p.1)
      (finProdFinEquiv.symm_apply_apply (r,j))
  simp only [hr]
  by_cases hx : a.val < b
  · rw [ite_eq_left hx,Finset.sum_eq_single (⟨a.val,hx⟩ : Fin b)]
    · simp [show Fin.castLE hb ⟨a.val,hx⟩ = a from rfl]
    · intro r _ hr'
      have hn : Fin.castLE hb r ≠ a := fun he => hr' (Fin.ext (congrArg (fun i : Fin d => i.val) he))
      simp [hn]
    · simp
  · have hn (r : Fin b) : Fin.castLE hb r ≠ a :=
      fun he => hx ((congrArg Fin.val he).symm ▸ r.isLt)
    simp [hx,hn]

lemma SlotHighest.of_path (hb : b ≤ d) {ψ : Cfg d (b*m) → ℂ} (hn : ψ ≠ 0)
    (hw : Extremal (fun i j => Gfull d (b*m) j i) ψ (fun i => (level b m i:ℂ)))
    (hp : ∀ p, murphy p ψ = (content p:ℂ) • ψ) :
    SlotHighest (row hb) ψ := by
  refine ⟨row_mono hb,hn,fun a => ?_,fun a b hab => hw.kill b a hab,?_⟩
  · rw [row_card]
    have hd : Gfull d (b*m) a a *ᵥ ψ = (level b m a:ℂ) • ψ := hw.diag a
    rw [hd,level]
    split <;> simp
  · apply exchange_rows (row_mono hb)
    intro p q he hy
    refine murphy_fix he (hp p) ?_
    rw [hp,content_increment he hy,Complex.ofReal_add,Complex.ofReal_one]

end Kpz.ThermalState.Fusion
