import Kpz.ThermalState.FusionPath
import Kpz.ThermalState.FusionEntries

/-!
# The eigenvalue of a product on the joint highest vector
-/

noncomputable section

open Kpz.Lax Matrix
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


open Kpz.Rows Kpz.Yangian Kpz.ThermalVertex

variable {α : Type} [Fintype α] [DecidableEq α]
    {L : Fin n → PairM α (Fin d)} {ξ : α → ℂ} {y : Cfg d n} {g : Fin n → ℂ}

/-- Triangularity on the register highest vector, at the slots of the
sorted output word. -/
structure Triangular (L : Fin n → PairM α (Fin d)) (ξ : α → ℂ)
    (y : Cfg d n) (g : Fin n → ℂ) : Prop where
  diag : ∀ p, entry (y p) (y p) (L p) *ᵥ ξ = g p • ξ
  kill : ∀ p j, j < y p → entry (y p) j (L p) *ᵥ ξ = 0

namespace Triangular

variable (h : Triangular L ξ y g)
include h

lemma equal {x : Cfg d n} (l : List (Fin n)) (hx : ∀ p ∈ l, x p = y p) :
    entriesAt L y x l *ᵥ ξ = (l.map g).prod • ξ := by
  induction l with
  | nil => simp [entriesAt]
  | cons p l ih =>
    change (entry _ _ _ * entriesAt L y x l) *ᵥ ξ = _
    rw [← Matrix.mulVec_mulVec,ih (fun _ h₁ => hx _ (List.mem_cons_of_mem _ h₁)),
      hx p List.mem_cons_self,mulVec_smul,h.diag,smul_smul,List.map_cons,
      List.prod_cons,mul_comm (l.map g).prod]

lemma vanishing {x : Cfg d n} {p : Fin n}
    (hp : x p < y p) (hx : ∀ q, p < q → x q = y q)
    (l : List (Fin n)) (hl : l.Pairwise (· < ·)) (hm : p ∈ l) :
    entriesAt L y x l *ᵥ ξ = 0 := by
  induction l with
  | nil => simp at hm
  | cons q l ih =>
    obtain ⟨ht,hl⟩ := List.pairwise_cons.mp hl
    change (entry (y q) (x q) (L q) * entriesAt L y x l) *ᵥ ξ = _
    rw [← Matrix.mulVec_mulVec]
    rcases List.mem_cons.mp hm with rfl|hm
    · rw [h.equal _ (fun k hk => hx k (ht _ hk)),mulVec_smul,h.kill _ _ hp,smul_zero]
    · rw [ih hl hm,mulVec_zero]

lemma action {ψ : Cfg d n → ℂ} (hw : SlotHighest y ψ) (a : α) :
    (orderedSlots L *ᵥ (fun p => ξ p.1 * ψ p.2)) (a,y) =
      (∏ p, g p) * (ξ a * ψ y) := by
  rw [apply_ordered,Finset.sum_eq_single y]
  · rw [h.equal _ (fun _ _ => rfl),← List.prod_toFinset _ (List.nodup_finRange _),
      show (List.finRange n).toFinset = Finset.univ by ext; simp,
      Pi.smul_apply,smul_eq_mul,mul_assoc]
  · intro x _ hx
    by_cases hz : ψ x = 0
    · rw [hz,mul_zero]
    obtain ⟨p,hp,hq⟩ := hw.last hz hx
    rw [h.vanishing hp hq _ (List.pairwise_lt_finRange _) (List.mem_finRange p),
      Pi.zero_apply,zero_mul]
  · simp

theorem eigenvalue {ψ : Cfg d n → ℂ} (hw : SlotHighest y ψ) (hn : ξ ≠ 0) {z : ℂ}
    (he : orderedSlots L *ᵥ (fun p => ξ p.1 * ψ p.2) = z • (fun p => ξ p.1 * ψ p.2)) :
    z = ∏ p, g p := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  have hh := congrFun he (a,y)
  rw [h.action hw, Pi.smul_apply,smul_eq_mul] at hh
  exact mul_right_cancel₀ (mul_ne_zero (show ξ a ≠ 0 from ha) hw.sorted_nonzero) hh.symm

end Triangular

end Kpz.ThermalState.Fusion
