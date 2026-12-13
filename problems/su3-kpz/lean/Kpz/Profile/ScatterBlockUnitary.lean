import Kpz.Profile.ScatterOrdering

/-!
# The matrix of the ordered block exchange

The product defining the comparison of coherent observables is the
same ordered crossing that intertwines the two quantum products. This
identification also holds after applying a multiplicative embedding.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (U : α → α → unitaryGroup ι ℂ)

lemma blockUnitary_cons (i : α) (L M : List α) :
    blockUnitary U (i :: L) M =
      ((M.map fun j => (U i j).val).reverse).prod * blockUnitary U L M := by
  simp [blockUnitary, List.flatMap_append]

lemma blockUnitary_unitary (L M : List α) : blockUnitary U L M ∈ unitaryGroup ι ℂ := by
  unfold blockUnitary
  apply Submonoid.list_prod_mem
  intro x hx
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hx)
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  exact (U i j).property

lemma blockUnitary_star (L M : List α) :
    (blockUnitary U L M)ᴴ * blockUnitary U L M = 1 :=
  UnitaryGroup.star_mul_self ⟨_, blockUnitary_unitary U L M⟩

variable {A : Type} [Monoid A] {F : Type} [FunLike F (Matrix ι ι ℂ) A]
  [MonoidHomClass F (Matrix ι ι ℂ) A] (f : F)

lemma map_blockUnitary (L M : List α) :
    f (blockUnitary U L M) = ExchangeSystem.crossing (fun i j => f (U i j).val) L M := by
  induction L with
  | nil => simp [blockUnitary, ExchangeSystem.crossing]
  | cons i L ih =>
    rw [blockUnitary_cons, map_mul, ih, map_list_prod]
    simp only [ExchangeSystem.crossing, ExchangeSystem.across, List.map_cons,
      List.prod_cons, List.map_reverse, List.map_map, Function.comp_def]

lemma blockUnitary_exchange {L M : List α} (hl : (L ++ M).Nodup)
    {W : α → A} (h : ExchangeSystem W (fun i j => f (U i j).val)) :
    f (blockUnitary U L M) * ((L.map W).prod * (M.map W).prod) =
      ((M.map W).prod * (L.map W).prod) * f (blockUnitary U L M) := by
  rw [map_blockUnitary]
  exact h.swap_lists hl

end Kpz.Profile.Scatter
