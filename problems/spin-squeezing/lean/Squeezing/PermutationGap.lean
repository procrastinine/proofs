module

public import Squeezing.AdjacentWords
public import Squeezing.PathGap

@[expose] public section


/-!
# Group-average gap comparison for an actual path

The edge set consists of n−1 bonds and the group is the full permutation
group of Fin n. No decomposition or diameter hypothesis is needed by users.
-/

namespace Squeezing.PermutationGap

open Equiv
open Squeezing.AdjacentWords Squeezing.PathGap

/-- Swap endpoints of the i-th edge of the path with n vertices. -/
def pathSwap {n : ℕ} (i : Fin (n-1)) : Perm (Fin n) :=
  swap ⟨i.val, by have := i.isLt; omega⟩ ⟨i.val+1, by have := i.isLt; omega⟩

private theorem index_of_adjacent {n : ℕ} {g : Perm (Fin n)} (ha : Adjacent g) :
    ∃ i : Fin (n-1), pathSwap i = g := by
  obtain ⟨a,b,h,rfl⟩ := ha
  have hi : a.val < n-1 := by have := b.isLt; omega
  let i : Fin (n-1) := ⟨a.val,hi⟩
  refine ⟨i,?_⟩
  unfold pathSwap
  congr 1
  exact Fin.ext h

private theorem encode {n : ℕ} (w : List (Perm (Fin n))) (h : ∀ g ∈ w, Adjacent g) :
    ∃ u : List (Fin (n-1)), u.map pathSwap = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons g w ih =>
    obtain ⟨i,hi⟩ := index_of_adjacent (h g (by simp))
    obtain ⟨u,hu⟩ := ih (fun b hb => h b (by simp [hb]))
    exact ⟨i::u,by simp [hi,hu]⟩

/-- A factorization with the actual edge indices and the stated quadratic bound. -/
theorem edge_word {n : ℕ} (σ : Perm (Fin n)) :
    ∃ u : List (Fin (n-1)), (u.map pathSwap).prod = σ ∧ u.length ≤ n^2 := by
  obtain ⟨w,hp,hl,ha⟩ := adjacent_word σ
  obtain ⟨u,hu⟩ := encode w ha
  refine ⟨u,by rwa [hu],?_⟩
  simpa [← hu] using! hl

private theorem walk_eq {n : ℕ} {E : Type*} (u : Perm (Fin n) → E → E)
    (hone : ∀ x, u 1 x = x)
    (hmul : ∀ (g h : Perm (Fin n)) x, u (g*h) x = u g (u h x))
    (w : List (Fin (n-1))) (v : E) :
    walk (fun i => u (pathSwap i)) w v = u (w.map pathSwap).prod v := by
  induction w with
  | nil => simp [walk, hone]
  | cons i w ih => simp [walk, ih, hmul]

/-- Off the permutation-invariant subspace, every isometric action obeys
the path Dirichlet-form estimate. Only adjacent isometries are required. -/
theorem permutation_gap {n : ℕ} (hn : 0 < n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : Perm (Fin n) → E → E)
    (hone : ∀ x, u 1 x = x)
    (hmul : ∀ (g h : Perm (Fin n)) x, u (g*h) x = u g (u h x))
    (hiso : ∀ (i : Fin (n-1)) (x y : E),
      ‖u (pathSwap i) x - u (pathSwap i) y‖ = ‖x-y‖) (v : E) :
    ‖offAverage u v‖^2 /(2*(n:ℝ)^4) ≤ energy (fun i : Fin (n-1) => u (pathSwap i)) v := by
  apply path_gap n (by exact_mod_cast hn) _ hiso u v
  intro g
  obtain ⟨w,hw,hl⟩ := edge_word g
  exact ⟨w,by rw [walk_eq u hone hmul, hw],by exact_mod_cast hl⟩

end Squeezing.PermutationGap
