import Kpz.ThermalVertex.Coefficients
import Kpz.LaxFamily.SectorChain

/-!
# Configuration matrix elements of an inhomogeneous ordered product
-/

noncomputable section

open Kpz.Lax Matrix
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


open Kpz.LaxFamily Kpz.Rows Kpz.Yangian Kpz.ThermalVertex

variable {α : Type} [Fintype α] [DecidableEq α]
    (L : Fin n → PairM α (Fin d))

def orderedSlots : PairM α (Cfg d n) :=
  ((List.finRange n).map (fun p => thA p (L p))).prod

def entriesAt (x y : Cfg d n) (l : List (Fin n)) : Mat α :=
  (l.map (fun p => entry (x p) (y p) (L p))).prod

lemma prefix_entries (l : List (Fin n)) (hl : l.Nodup) (x y : Cfg d n) (a b : α) :
    (l.map (fun p => thA p (L p))).prod (a,x) (b,y) =
      if ∀ j, j ∉ l → x j = y j then entriesAt L x y l a b else 0 := by
  induction l generalizing a x with
  | nil =>
    have he : (∀ j, j ∉ ([] : List (Fin n)) → x j = y j) ↔ x = y :=
      ⟨fun h => funext fun j => h j (by simp),by rintro rfl j _; rfl⟩
    simp only [he,entriesAt,List.map_nil,List.prod_nil,Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,List.prod_cons,thA_apply,thF_mul_apply]
    have hx (z : Fin d) : (∀ j, j ∉ l → Function.update x p z j = y j) ↔
        z = y p ∧ (∀ j, j ∉ p::l → x j = y j) := by
      constructor
      · intro h
        refine ⟨by simpa using h p hp,fun j hj => ?_⟩
        rw [List.mem_cons,not_or] at hj
        simpa only [Function.update_of_ne hj.1] using h j hj.2
      · rintro ⟨rfl,h⟩ j hj
        by_cases he : j = p
        · simp [he]
        · rw [Function.update_of_ne he]
          exact h _ (by simp [he,hj])
    have he : entriesAt L (Function.update x p (y p)) y l = entriesAt L x y l := by
      apply congrArg List.prod
      exact List.map_congr_left fun j hj => by
        rw [Function.update_of_ne (show j ≠ p by rintro rfl; exact hp hj)]
    simp_rw [ih hl,hx]
    by_cases hc : ∀ j, j ∉ p::l → x j = y j
    · simp only [eq_true hc,and_true,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
        ite_true,he]
      simp only [entriesAt,List.map_cons,List.prod_cons,Matrix.mul_apply,entry_apply]
    · simp only [eq_false hc,and_false,ite_false,mul_zero,Finset.sum_const_zero]

lemma entries_ordered (x y : Cfg d n) :
    entry x y (orderedSlots L) = entriesAt L x y (List.finRange n) := by
  ext a b
  rw [entry_apply,orderedSlots,prefix_entries L _ (List.nodup_finRange _),ite_eq_left]
  simp [List.mem_finRange]

lemma apply_ordered (ξ : α → ℂ) (ψ : Cfg d n → ℂ) (x : Cfg d n) (a : α) :
    (orderedSlots L *ᵥ (fun p => ξ p.1 * ψ p.2)) (a,x) =
      ∑ y, (entriesAt L x y (List.finRange n) *ᵥ ξ) a * ψ y := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  rw [← entries_ordered, Matrix.mulVec,dotProduct, Finset.sum_mul]
  simp only [entry_apply,mul_assoc]

end Kpz.ThermalState.Fusion
