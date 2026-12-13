import Gacs.Born

/-!
# Coherent input errors in a noisy update

Some input basis components disagree with the classical record. A
bound on the norm projected onto each prescribed set of disagreements
suffices. Resolve the input only as needed, in the same expansion that
pays for gate errors. Purifications and retained bath modes can be
included in the basis index.
-/

open Finset
open scoped NNReal
noncomputable section
namespace Gacs.Hybrid

variable {X Ω : Type*} [DecidableEq X] [Fintype Ω]

/-- The subset of input tests that fail is a function of the basis index.
Neither a product state nor a diagonal density matrix is assumed. -/
structure Input (X Ω : Type*) [Fintype Ω] where
  bad : Ω → Finset X
  v : Ket Ω
  cost : X → ℝ≥0
  bound : ∀ D : Finset X, ‖select {a | D ⊆ bad a} v‖₊ ≤ ‖v‖₊ * ∏ i ∈ D, cost i

namespace Input
variable (p : Input X Ω)

def part (A D : Finset X) := select {a | Disjoint A (p.bad a) ∧ D ⊆ p.bad a} p.v

omit [DecidableEq X] in
theorem part_le (A D : Finset X) : ‖p.part A D‖₊ ≤ ‖p.v‖₊ * ∏ i ∈ D, p.cost i := by
  classical
  have he : p.part A D = select {a | Disjoint A (p.bad a)}
      (select {a | D ⊆ p.bad a} p.v) := by
    ext a
    simp [part,select_apply,ite_and]
  exact he ▸ (select_le _ _).trans (p.bound D)

omit [DecidableEq X] in
theorem part_empty : p.part ∅ ∅ = p.v := by
  classical
  ext a
  simp [part,select_apply]

theorem part_split (A D : Finset X) (i : X) :
    p.part A D = p.part (insert i A) D + p.part A (insert i D) := by
  classical
  ext a
  by_cases h : i ∈ p.bad a <;>
    simp [part,select_apply,disjoint_insert_left,h,insert_subset_iff]

omit [DecidableEq X] in
theorem side {A D : Finset X} {a : Ω} (ha : p.part A D a ≠ 0) :
    p.v a ≠ 0 ∧ Disjoint A (p.bad a) := by
  classical
  simp only [part,select_apply,Set.mem_ofPred_eq] at ha
  split at ha
  · exact ⟨ha,(by assumption : Disjoint A (p.bad a) ∧ D ⊆ p.bad a).1⟩
  · contradiction

end Input

namespace Circuit
variable (c : Circuit (Ket Ω)) (p : Input X Ω)

omit [DecidableEq X] in
theorem run_add (A D : Finset ℕ) (v w : Ket Ω) (n : ℕ) :
    c.run A D (v+w) n = c.run A D v n + c.run A D w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih,map_add]; rfl

def price (n : ℕ) : X ⊕ ℕ → ℝ≥0 :=
  Sum.elim p.cost (fun i => if i < n then c.cost i else 1)

def withInput (n : ℕ) (B : Set Ω) : Expansion (X ⊕ ℕ) where
  amp A D := ‖select B (c.run A.toRight D.toRight (p.part A.toLeft D.toLeft) n)‖₊
  cost := c.price p n
  M := ‖p.v‖₊
  bound A D _ := by
    refine (select_le B _).trans ((c.run_bound _ _ _ n).trans ?_)
    rw [prod_sum_eq_prod_toLeft_mul_prod_toRight, ← mul_assoc]
    exact mul_le_mul_left (p.part_le _ _) _
  split A D i _ ha hd := by
    cases i with
    | inl i =>
      simp only [toLeft_insert_inl,toRight_insert_inl]
      rw [p.part_split A.toLeft D.toLeft i,c.run_add,map_add]
      exact nnNorm_add_le _ _
    | inr i =>
      simp only [toLeft_insert_inr,toRight_insert_inr]
      by_cases hi : i < n
      · rw [c.run_split _ _ _ hi (by simpa) (by simpa),map_add]
        exact nnNorm_add_le _ _
      · rw [(c.run_before _ _ _ (le_of_not_gt hi)).1]
        exact le_add_right le_rfl

end Circuit
end Gacs.Hybrid
