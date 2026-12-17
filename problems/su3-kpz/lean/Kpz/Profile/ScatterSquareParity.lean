import Kpz.Profile.ScatterLeadingVector
import Kpz.LaxFamily.WedgeAux

/-!
# Exchange parity from commuting transfers

Each transfer moved from one register to the other gives a minus
sign on a highest vector. Since the transfers commute, the sign
after moving an entire creation word depends only on its length.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily
open scoped ComplexOrder

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  (R : RectangleModule ι d a s) {z : ι × ι → ℂ} {μ : Fin d → ℂ}

lemma commute_word (p : Transfer d a) (L : List (Transfer d a)) :
    Commute (R.step p) (L.map R.step).prod := by
  induction L with
  | nil => exact Commute.one_right _
  | cons q L ih =>
    rw [List.map_cons,List.prod_cons]
    exact (R.step_commute p q).mul_right ih

lemma pull_word (h : Extremal R.pairAction z μ) (L : List (Transfer d a)) (v : ι → ℂ) :
    vectorTest z (pairVector (R.create L) v) =
      (-1 : ℂ)^L.length * R.leadingTest z ((L.map R.step).prod *ᵥ v) := by
  induction L generalizing v with
  | nil => simp [R.create_nil,R.leadingTest_apply]
  | cons p L ih =>
    have hp : p.src < p.dst := show p.src.val < p.dst.val from p.inside.trans_le p.outside
    have he := h.pull R.herm R.herm hp (R.create L) v
    rw [R.create_cons,show R.step p = R.X p.src p.dst from rfl,
      eq_neg_of_add_eq_zero_left he,ih,← show R.step p = R.X p.src p.dst from rfl,
      mulVec_mulVec,← (R.commute_word p L).eq,List.map_cons,List.prod_cons,
      List.length_cons,pow_succ]
    ring

lemma swap_action (z : ι × ι → ℂ) : swapM *ᵥ z = z ∘ Prod.swap := by
  funext ⟨i,j⟩
  simp [swapM,mulVec,dotProduct,Fintype.sum_prod_type,ite_and]

lemma transfer_sign (h : Extremal R.pairAction z μ) (L : List (Transfer d a)) :
    R.leadingTest (swapM *ᵥ z) (R.create L) =
      (-1 : ℂ)^L.length * R.leadingTest z (R.create L) := by
  refine Eq.trans ?_ (R.pull_word h L R.ξ)
  rw [swap_action,R.leadingTest_apply,vectorTest_apply,vectorTest_apply]
  simp only [dotProduct,Pi.star_apply,Function.comp_apply,pairVector,Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [mul_comm]

theorem parity (h : Extremal R.pairAction z μ) (n : ℕ)
    (hl : ∀ L, R.leadingTest z (R.create L) ≠ 0 → L.length = n) :
    swapM *ᵥ z = ((-1:ℂ)^n) • z := by
  have hh : Extremal R.pairAction (swapM *ᵥ z) μ := by
    rw [swap_action]
    exact h.flip
  apply sub_eq_zero.mp
  by_contra hn
  have ht : Extremal R.pairAction (swapM *ᵥ z - (-1:ℂ)^n • z) μ := by
    rw [sub_eq_add_neg,← neg_smul]
    exact hh.vector_add (h.vector_smul _)
  obtain ⟨L,hL⟩ := R.creation_test (R.leadingTest_nonzero R.herm ht hn)
  apply hL
  have he := R.transfer_sign h L
  rw [R.leadingTest_apply,vectorTest_apply,star_sub,sub_dotProduct,star_smul,
    smul_dotProduct,star_pow,star_neg,star_one,smul_eq_mul]
  rw [R.leadingTest_apply,vectorTest_apply] at he
  rw [he]
  change (-1:ℂ)^L.length * R.leadingTest z (R.create L) -
      (-1:ℂ)^n * R.leadingTest z (R.create L) = 0
  by_cases hz : R.leadingTest z (R.create L) = 0
  · rw [hz,mul_zero,mul_zero,sub_zero]
  rw [hl L hz,sub_self]

end Kpz.Profile.Scatter.RectangleModule
