module

public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section


/-!
# Adjacent transpositions on a path

Every permutation of n wires factors into ≤ n(n−1)/2 swaps of consecutive
wires. The word is a list of actual permutations with the mathlib product.
-/

namespace Squeezing.AdjacentWords

open Equiv

def Adjacent {n : ℕ} (g : Perm (Fin n)) : Prop :=
  ∃ a b : Fin n, a.val + 1 = b.val ∧ g = swap a b

private def liftPerm {n : ℕ} : Perm (Fin n) →* Perm (Fin (n+1)) where
  toFun p := Perm.decomposeFin.symm (0,p)
  map_one' := by simp; rfl
  map_mul' a b := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem lift_swap {n : ℕ} (a b : Fin n) :
    liftPerm (swap a b) = swap a.succ b.succ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [liftPerm, swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
  · simp [liftPerm, (Fin.succ_injective n).map_swap]

private theorem lift_adjacent {n : ℕ} {g : Perm (Fin n)} (hg : Adjacent g) :
    Adjacent (liftPerm g) := by
  obtain ⟨a,b,h,rfl⟩ := hg
  exact ⟨a.succ,b.succ,by simpa using! congrArg Nat.succ h,lift_swap a b⟩

private theorem fixes_zero {n : ℕ} (p : Perm (Fin (n+1))) (hp : p 0 = 0) :
    ∃ q, liftPerm q = p := by
  obtain ⟨⟨a,q⟩,hq⟩ := Perm.decomposeFin.symm.surjective p
  have h := congrArg (fun g : Perm (Fin (n+1)) => g 0) hq
  simp only [Perm.decomposeFin_symm_apply_zero, hp] at h
  subst a
  exact ⟨q,hq⟩

/-- Route wire zero to a specified position by walking right along the path. -/
private theorem route (n k : ℕ) (hk : k < n+1) :
    ∃ w : List (Perm (Fin (n+1))), w.prod 0 = ⟨k,hk⟩ ∧
      w.length = k ∧ ∀ g ∈ w, Adjacent g := by
  induction k with
  | zero => exact ⟨[],rfl,rfl,by simp⟩
  | succ k ih =>
    have hk' : k < n+1 := by omega
    let a : Fin (n+1) := ⟨k,hk'⟩
    let b : Fin (n+1) := ⟨k+1,hk⟩
    obtain ⟨w,hw,hl,ha⟩ := ih hk'
    refine ⟨swap a b :: w, ?_, by simp [hl], ?_⟩
    · change (swap a b * w.prod) 0 = b
      rw [Perm.mul_apply, hw]
      exact swap_apply_left a b
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | h
      · exact ⟨a,b,rfl,rfl⟩
      · exact ha _ h

def budget : ℕ → ℕ
  | 0 => 0
  | n+1 => n + budget n

theorem twice_budget (n : ℕ) : 2*budget n = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [budget, Nat.mul_add, ih, Nat.add_sub_cancel]
    cases n with
    | zero => rfl
    | succ m => simp only [Nat.add_sub_cancel]; grind

theorem adjacent_word_triangle {n : ℕ} (σ : Perm (Fin n)) :
    ∃ w : List (Perm (Fin n)), w.prod = σ ∧ w.length ≤ budget n ∧ ∀ g ∈ w, Adjacent g := by
  induction n with
  | zero =>
    exact ⟨[],Subsingleton.elim _ _,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨v,hp,hv,ha⟩ := route n (σ 0).val (σ 0).isLt
    have hp' : v.prod 0 = σ 0 := hp
    have hz : (v.prod⁻¹ * σ) 0 = 0 := by
      rw [Perm.mul_apply, ← hp', Perm.inv_def, Equiv.symm_apply_apply]
    obtain ⟨q,hq⟩ := fixes_zero _ hz
    obtain ⟨w,hw,hl,hs⟩ := ih q
    refine ⟨v ++ w.map liftPerm, ?_, ?_, ?_⟩
    · rw [List.prod_append, List.prod_hom, hw, hq, mul_inv_cancel_left]
    · simp only [List.length_append, List.length_map, hv, budget]
      exact Nat.add_le_add (Nat.le_of_lt_succ (σ 0).isLt) hl
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact ha _ h
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        exact lift_adjacent (hs _ hx)

theorem adjacent_word {n : ℕ} (σ : Perm (Fin n)) :
    ∃ w : List (Perm (Fin n)), w.prod = σ ∧ w.length ≤ n^2 ∧ ∀ g ∈ w, Adjacent g := by
  obtain ⟨w,hp,hl,ha⟩ := adjacent_word_triangle σ
  refine ⟨w,hp,hl.trans ?_,ha⟩
  have h := twice_budget n
  have hb : n*(n-1) ≤ n*n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [pow_two]
  omega

end Squeezing.AdjacentWords
