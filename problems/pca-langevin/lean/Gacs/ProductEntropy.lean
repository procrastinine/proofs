import Gacs.EntropyChain

/-!
# Tensorization for a product reference

A single letter under the reference is independent of the others.
Consequently its conditional entropy cost increases when all the other
letters are revealed. Summing along any ordering gives the full inequality.
-/

noncomputable section
namespace Gacs.Erasure
open Finset

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def productLaw (r : I → A → ℝ) (x : I → A) := ∏ i, r i (x i)

omit [DecidableEq A] in
theorem product_mass {r : I → A → ℝ} (h : ∀ i, ∑ a, r i a = 1) :
    ∑ x, productLaw r x = 1 := by
  unfold productLaw
  rw [← Fintype.prod_sum r]
  simp [h]

def swapLetter (i : I) : Equiv.Perm ((I → A) × A) where
  toFun u := (Function.update u.1 i u.2, u.1 i)
  invFun u := (Function.update u.1 i u.2, u.1 i)
  left_inv u := by simp
  right_inv u := by simp

omit [Fintype A] [DecidableEq A] in
theorem swapLaw (r : I → A → ℝ) (i : I) (x : I → A) (a : A) :
    productLaw r (Function.update x i a) * r i (x i) = productLaw r x * r i a := by
  have he : ∏ j ∈ univ.erase i, r j (Function.update x i a j) =
      ∏ j ∈ univ.erase i, r j (x j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  unfold productLaw
  rw [← mul_prod_erase _ (fun j => r j (Function.update x i a j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => r j (x j)) (mem_univ i),he,Function.update_self]
  ring

def readLetter (z : A) (i : I) (x : I → A) := (mask z (univ.erase i) x, x i)

theorem independent_letter {r : I → A → ℝ} (h : ∀ i, ∑ a, r i a = 1)
    (z : A) (i : I) :
    push (readLetter z i) (productLaw r) =
      pairLaw (push (mask z (univ.erase i)) (productLaw r)) (r i) := by
  funext y
  let F := fun u : (I → A) × A =>
    if readLetter z i u.1 = y then productLaw r u.1 * r i u.2 else 0
  have h1 : ∑ u, F u = push (readLetter z i) (productLaw r) y := by
    rw [Fintype.sum_prod_type,push,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases he : readLetter z i x = y <;> simp [F,he,← mul_sum,h i]
  rw [← h1,← Equiv.sum_comp (swapLetter i) F,Fintype.sum_prod_type,
    pairLaw,push,sum_filter,sum_mul]
  refine sum_congr rfl ?_
  intro x _
  have hm (a : A) : readLetter z i (Function.update x i a) =
      (mask z (univ.erase i) x, a) := by
    rw [readLetter,Function.update_self]
    congr 1
    ext j
    by_cases he : j = i
    · simp [mask,he]
    · simp [mask,he]
  change ∑ a, (if readLetter z i (Function.update x i a) = y then
      productLaw r (Function.update x i a) * r i (x i) else 0) = _
  rcases y with ⟨v,b⟩
  by_cases hy : mask z (univ.erase i) x = v <;> simp [hm,swapLaw,hy]

theorem same_information {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {p q : X → ℝ} (h : Valid p q)
    (f : X → Y) (g : X → Z) (u : Y → Z) (v : Z → Y)
    (hu : u ∘ f = g) (hv : v ∘ g = f) :
    kl (push f p) (push f q) = kl (push g p) (push g q) := by
  have h1 := process (h.pushforward f) u
  have h2 := process (h.pushforward g) v
  rw [← push_comp,← push_comp,hu] at h1
  rw [← push_comp,← push_comp,hv] at h2
  exact h2.antisymm h1

theorem reveal (z : A) (i : I) {p q : (I → A) → ℝ} (h : Valid p q)
    (S : Finset I) :
    kl (push (fun x => (mask z S x,x i)) p) (push (fun x => (mask z S x,x i)) q)
      = info z p q (insert i S) := by
  refine same_information h _ (mask z (insert i S))
    (fun u => Function.update u.1 i u.2) (fun x => (mask z S x,x i)) ?_ ?_
  · funext x j
    by_cases e : j = i <;> simp [mask,e]
  · funext x
    exact Prod.ext (congrFun (mask_subset z (subset_insert i S)) x) (by simp [mask])

theorem marginal_cost {r : I → A → ℝ} (hr : ∀ i, ∑ a, r i a = 1)
    {p : (I → A) → ℝ} (h : Valid p (productLaw r)) (z : A) (i : I)
    {S : Finset I} (hi : i ∉ S) :
    info z p (productLaw r) (insert i S) - info z p (productLaw r) S ≤
    kl p (productLaw r) - info z p (productLaw r) (univ.erase i) := by
  let g := mask z S
  let f := readLetter z i
  let k := fun u : (I → A) × A => (g u.1, u.2)
  have hs : S ⊆ (univ : Finset I).erase i := by
    intro j hj
    exact mem_erase.mpr ⟨fun e => hi (e ▸ hj),mem_univ _⟩
  have he : k ∘ f = fun x => (mask z S x,x i) := by
    funext x
    exact Prod.ext (congrFun (mask_subset z hs) x) rfl
  have hp : Prod.fst ∘ f = mask z (univ.erase i) := rfl
  have hv := h.pushforward f
  have hb : push f (productLaw r) =
      pairLaw (push (mask z (univ.erase i)) (productLaw r)) (r i) := independent_letter hr z i
  rw [hb] at hv
  have hm := loss_mono (hr i) hv g
  dsimp only at hm
  rw [← hb,← push_comp,← push_comp,he,reveal z i h S,
    ← push_comp f Prod.fst,hp,← push_comp,← push_comp,mask_subset z hs] at hm
  have ha : kl (push f p) (push f (productLaw r)) = kl p (productLaw r) := by
    have hh := reveal z i h (univ.erase i)
    rw [insert_erase (mem_univ i),info_full] at hh
    exact hh
  rw [ha] at hm
  exact hm

theorem product_tensorizes {r : I → A → ℝ}
    (hr : ∀ i, ∑ a, r i a = 1) (z : A) : Tensorizes (productLaw r) z 1 := by
  intro p h hp
  have hi (S : Finset I) : info z p (productLaw r) S ≤
      ∑ i ∈ S, (kl p (productLaw r) - info z p (productLaw r) (univ.erase i)) := by
    induction S using Finset.induction_on with
    | empty =>
      have e : push (mask z (∅ : Finset I)) p = push (mask z ∅) (productLaw r) := by
        funext x
        simp only [push,sum_filter, show mask z (∅ : Finset I) =
          fun _ _ => z by ext; simp [mask]]
        by_cases he : (fun _ : I => z) = x <;> simp [he,hp,product_mass hr]
      rw [info,e,sum_empty]
      refine le_of_eq (sum_eq_zero fun x _ => ?_)
      by_cases hz : push (mask z ∅) (productLaw r) x = 0
      · simp [entry,hz]
      · simp [entry,div_self hz]
    | @insert i S hS ih =>
      rw [sum_insert hS]
      exact (sub_le_iff_le_add.mp (marginal_cost hr h z i hS)).trans
        (add_le_add le_rfl ih)
  simpa using hi univ

end Gacs.Erasure
