import Kpz.ThermalState.FusionPathAction
import Kpz.ThermalState.FusionSlotGate

/-!
# Permuting the physical slots of a row
-/

noncomputable section

open Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Yangian Kpz.ThermalVertex
open Kpz.Profile.Scatter Matrix Finset Equiv
open scoped Topology BigOperators Kronecker

namespace Kpz.ThermalState.Fusion

variable {n d a s b m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {p q : Fin n}

def permuteSlots (α : Type) (d : ℕ) (σ : Perm (Fin n)) : Perm (α × Cfg d n) where
  toFun x := (x.1, x.2 ∘ σ)
  invFun x := (x.1, x.2 ∘ σ.symm)
  left_inv x := by simp [Function.comp_assoc]
  right_inv x := by simp [Function.comp_assoc]

def slotPerm (α : Type) [Fintype α] [DecidableEq α] (d n : ℕ) :
    Perm (Fin n) →* PairM α (Cfg d n) where
  toFun σ := (permuteSlots α d σ).permMatrix ℂ
  map_one' := by
    have e : permuteSlots α d (1 : Perm (Fin n)) = 1 := by ext <;> rfl
    rw [e,permMatrix_one]
  map_mul' σ τ := by
    have e : permuteSlots α d (σ*τ) = permuteSlots α d τ * permuteSlots α d σ := by
      ext <;> rfl
    rw [e,permMatrix_mul]

lemma slotPerm_apply (σ : Perm (Fin n)) (v : α × Cfg d n → ℂ) (a : α) (x : Cfg d n) :
    (slotPerm α d n σ *ᵥ v) (a,x) = v (a,x ∘ σ) := by
  change ((permuteSlots α d σ).toPEquiv.toMatrix *ᵥ v) _ = _
  rw [PEquiv.toMatrix_toPEquiv_mulVec]
  rfl

lemma slotPerm_left (σ : Perm (Fin n)) (M : PairM α (Cfg d n)) (a b : α) (x y : Cfg d n) :
    (slotPerm α d n σ * M) (a,x) (b,y) = M (a,x ∘ σ) (b,y) := by
  change (((permuteSlots α d σ).toPEquiv.toMatrix : PairM α (Cfg d n)) * M) (a,x) (b,y) = _
  rw [PEquiv.toMatrix_toPEquiv_mul]
  rfl

lemma slotPerm_right (σ : Perm (Fin n)) (M : PairM α (Cfg d n)) (a b : α) (x y : Cfg d n) :
    (M * slotPerm α d n σ) (a,x) (b,y) = M (a,x) (b,y ∘ σ.symm) := by
  change (M * ((permuteSlots α d σ).toPEquiv.toMatrix : PairM α (Cfg d n))) (a,x) (b,y) = _
  rw [PEquiv.mul_toMatrix_toPEquiv]
  rfl

lemma slot_entry (M : PairM α (Fin d)) (p : Fin n) (a b : α) (x y : Cfg d n) :
    thA p M (a,x) (b,y) =
      if ∀ j, j ≠ p → x j = y j then M (a,x p) (b,y p) else 0 := by
  simpa [entriesAt,entry_apply] using
    prefix_entries (fun _ => M) [p] (by simp) x y a b

lemma slot_equivariant (M : PairM α (Fin d)) (σ : Perm (Fin n)) (p : Fin n) :
    slotPerm α d n σ * thA p M = thA (σ p) M * slotPerm α d n σ := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have he : (∀ j, j ≠ p → (x ∘ σ) j = y j) ↔
      ∀ j, j ≠ σ p → x j = (y ∘ σ.symm) j := by
    rw [σ.forall_congr_left]
    simp [σ.symm_apply_eq]
  rw [slotPerm_left,slotPerm_right,slot_entry,slot_entry]
  by_cases h : ∀ j, j ≠ p → (x ∘ σ) j = y j
  · rw [ite_eq_left h,ite_eq_left (he.mp h)]
    simp
  rw [ite_eq_right h,ite_eq_right (mt he.mpr h)]

def localized (n : ℕ) (X : Matrix (Fin d) (Fin d) (Mat α)) (p : Fin n) :=
  thA p (flatten X)

variable (X : Matrix (Fin d) (Fin d) (Mat α))

lemma localized_pair (hp : p ≠ q) (u v : α) (x y : Cfg d n) :
    (localized n X p * localized n X q) (u,x) (v,y) =
    if ∀ j, j ≠ p → j ≠ q → x j = y j then
      (X (x p) (y p) * X (x q) (y q)) u v else 0 := by
  have ht (i j : Fin d) : entry i j (flatten X) = X i j := rfl
  simpa [entriesAt,localized,ht,not_or,and_imp] using
    prefix_entries (fun _ => flatten X) [p,q] (by simp [hp]) x y u v

lemma slot_swap (hp : p ≠ q) (u v : α) (x y : Cfg d n) :
    (localized n X q * slotPerm α d n (swap p q)) (u,x) (v,y) =
    if ∀ j, j ≠ p → j ≠ q → x j = y j then
      (if x p = y q then X (x q) (y p) else 0) u v else 0 := by
  have h : (∀ j, j ≠ q → x j = (y ∘ swap p q) j) ↔
      (∀ j, j ≠ p → j ≠ q → x j = y j) ∧ x p = y q := by
    constructor
    · intro he
      exact ⟨fun j hj hj' => by simpa [swap_apply_of_ne_of_ne hj hj'] using he j hj',
        by simpa using he p hp⟩
    · rintro ⟨he,hp'⟩ j hj
      by_cases h₀ : j = p
      · simpa [h₀]
      simpa [swap_apply_of_ne_of_ne h₀ hj] using he j h₀ hj
  rw [localized,slotPerm_right,slot_entry,Equiv.symm_swap]
  simp only [Function.comp_apply,swap_apply_right,flatten_apply]
  split_ifs <;> simp_all

end Kpz.ThermalState.Fusion
