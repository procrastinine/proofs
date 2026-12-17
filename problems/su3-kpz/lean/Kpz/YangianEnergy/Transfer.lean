import Kpz.Yangian.RationalSquare
import Kpz.Rows.Commute

/-!
# Commuting periodic transfer matrices

Take the normalized auxiliary trace of an ordered product of local
gates. The interchange relation only needs to hold at the sites of
that product. Neither homogeneity nor the Yangian origin of the
gates is required for the trace argument.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite

namespace Kpz.Yangian

namespace Periodic

variable {d L : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Factors are written in matrix product order. -/
def monodromy (W : Fin L → PairM α (Fin d)) (l : List (Fin L)) : PairM α (Cfg d L) :=
  (l.map (fun i => thA i (W i))).prod

lemma monodromy_append (W : Fin L → PairM α (Fin d)) (l l' : List (Fin L)) :
    monodromy W (l ++ l') = monodromy W l * monodromy W l' := by
  simp only [monodromy, List.map_append, List.prod_append]

lemma monodromy_cons (W : Fin L → PairM α (Fin d)) (i : Fin L) (l : List (Fin L)) :
    monodromy W (i::l) = thA i (W i) * monodromy W l := by
  rw [monodromy, List.map_cons, List.prod_cons]
  rfl

lemma homogeneous (G : Gate α d) :
    monodromy (fun _ => G.R) (lI L) = G.Ug := rfl

section Double

variable (M : PairM α (Cfg d L)) (N : PairM β (Cfg d L))

lemma first_trace :
    (VA2 α β d L).ptr (eA2 β M) = siteHom (α × β) (Cfg d L) (ptrA M) := by
  rw [← eA2_site (β := β), ← stdMU_ptr, VA2, ← MU.ptr_map]

lemma second_trace :
    (VB2 α β d L).ptr (eB2 α N) = siteHom (α × β) (Cfg d L) (ptrA N) := by
  rw [← eB2_site (α := α), ← stdMU_ptr, VB2, ← MU.ptr_map]

variable [Nonempty α] [Nonempty β]

lemma double_trace :
    ptrA (eA2 β M * eB2 α N) = ptrA M * ptrA N := by
  apply siteHom_injective (α := α × β)
  have hc : (VA2 α β d L).Comm (siteHom (α × β) (Cfg d L) (ptrA N)) := by
    rw [← eB2_site (α := α)]
    exact VA2_comm_eB2 _
  rw [← ptr_VA2_VB2, MU.ptr_mul_left _ (VB2_comm_eA2 _), second_trace,
    MU.ptr_mul_right _ hc, first_trace, map_mul]

lemma double_trace' :
    ptrA (eB2 α N * eA2 β M) = ptrA N * ptrA M := by
  apply siteHom_injective (α := α × β)
  have hc : (VA2 α β d L).Comm (siteHom (α × β) (Cfg d L) (ptrA N)) := by
    rw [← eB2_site (α := α)]
    exact VA2_comm_eB2 _
  rw [← ptr_VA2_VB2, MU.ptr_mul_right _ (VB2_comm_eA2 _), second_trace,
    MU.ptr_mul_left _ hc, first_trace, map_mul]

end Double

private theorem semiconj_list {M ι : Type*} [Monoid M] {z : M}
    (f g : ι → M) (l : List ι) (h : ∀ i ∈ l, SemiconjBy z (f i) (g i)) :
    SemiconjBy z (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => simp [SemiconjBy]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul_right (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

/-- The row interchange identity follows from one-site identities. -/
theorem interchange (U : PairM α β) (W : Fin L → PairM α (Fin d))
    (Z : Fin L → PairM β (Fin d)) {l : List (Fin L)} (hl : l.Nodup)
    (hi : ∀ i ∈ l, emb12 U * emb13 (W i) * emb23 (Z i) =
      emb23 (Z i) * emb13 (W i) * emb12 U) :
    SemiconjBy (auxHom (α × β) (Cfg d L) U)
      (eA2 β (monodromy W l) * eB2 α (monodromy Z l))
      (eB2 α (monodromy Z l) * eA2 β (monodromy W l)) := by
  let a := fun i => eA2 β (thA i (W i))
  let b := fun i => eB2 α (thA i (Z i))
  have hc (i j : Fin L) (hij : i ≠ j) : Commute (a i) (b j) :=
    commute_eA2_eB2 hij _ _
  have h₁ : eA2 β (monodromy W l) = (l.map a).prod := by
    rw [monodromy, map_list_prod, List.map_map]
    rfl
  have h₂ : eB2 α (monodromy Z l) = (l.map b).prod := by
    rw [monodromy, map_list_prod, List.map_map]
    rfl
  rw [h₁, h₂, ← list_prod_mul_distrib a b l hl (fun i _ j _ h => (hc j i h.symm).symm),
    ← list_prod_mul_distrib b a l hl (fun i _ j _ h => hc i j h)]
  apply semiconj_list
  intro i hei
  have he := congrArg (rho3 α β d) (hi i hei)
  rw [map_mul, map_mul, map_mul, map_mul, rho3_emb12, rho3_emb13, rho3_emb23,
    mul_assoc] at he
  have hm := congrArg (thA i) he
  simp only [map_mul, thA_aux, ← eA2_thA, ← eB2_thA] at hm
  exact hm

theorem trace_commute [Nonempty α] [Nonempty β] {U : PairM α β} (hu : Uᴴ * U = 1)
    (W : Fin L → PairM α (Fin d)) (Z : Fin L → PairM β (Fin d))
    {l : List (Fin L)} (hl : l.Nodup) (hi : ∀ i ∈ l,
      emb12 U * emb13 (W i) * emb23 (Z i) = emb23 (Z i) * emb13 (W i) * emb12 U) :
    Commute (ptrA (monodromy W l)) (ptrA (monodromy Z l)) := by
  have he := (interchange U W Z hl hi).eq
  have hu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  show _ * _ = _ * _
  rw [← double_trace, ← double_trace']
  have hm := congrArg (fun M => ptrA (M * auxHom (α × β) (Cfg d L) Uᴴ)) he
  rw [mul_assoc, ptrA_aux_mul, mul_assoc, ← map_mul, hu, map_one, mul_one, mul_assoc,
    ← map_mul, hu', map_one, mul_one] at hm
  exact hm

end Periodic

namespace RationalSquare

open Periodic

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)

def transfer (L : ℕ) (u : ℝ) : Matrix (Cfg d L) (Cfg d L) ℂ :=
  ptrA (monodromy (fun _ => Q.R u) (lI L))

theorem transfer_commute [NeZero d] (L : ℕ) (u v : ℝ) :
    Commute (Q.transfer L u) (Q.transfer L v) := by
  refine trace_commute (U := Q.R (u-v)) (Q.labels.unitary (u-v)).1 _ _ (lI_nodup L) ?_
  intro i _
  simpa only [sub_zero] using Q.braid u v 0

end RationalSquare

end Kpz.Yangian
