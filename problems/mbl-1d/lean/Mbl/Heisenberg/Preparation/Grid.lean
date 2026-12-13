module

public import Mbl.Heisenberg.Preparation.Extension

/-!
# Separated classical levels on an affine line
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg

/-- Unions indexed by pairs of configurations are used twice. First
each pair can exclude at most one possible reference point, then a
single holomorphic test excludes a bounded number of sample points. -/
lemma count_union {α β : Type*} [Fintype α] (S : Finset β) (P : α → β → Prop)
    {K : ℝ} (hc : ∀ j ∈ S, ∃ i, P i j)
    (hb : ∀ i (T : Finset β), T ⊆ S → (∀ j ∈ T, P i j) → (T.card:ℝ) ≤ K) :
    (S.card:ℝ) ≤ dim α * K := by
  classical
  let T := fun i => S.filter (P i)
  have hs : S ⊆ univ.biUnion T := by
    intro j hj
    obtain ⟨i,hi⟩ := hc j hj
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hj,hi⟩⟩
  have hcard := (card_le_card hs).trans card_biUnion_le
  calc
    _ ≤ ∑ i, ((T i).card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _i : α, K := sum_le_sum fun i _ => hb i _ (filter_subset _ _)
      (fun _ hj => (mem_filter.mp hj).2)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

variable {L : ℕ}

def grid (j : Fin L) : ℝ := j.val / (L:ℝ)

lemma grid_mem (j : Fin L) : grid j ∈ Set.Icc (0:ℝ) 1 := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  exact ⟨div_nonneg (by positivity) hl.le,(div_le_one hl).mpr (by exact_mod_cast j.isLt.le)⟩

lemma grid_abs (j : Fin L) : |grid j| ≤ 1 := by
  rw [abs_of_nonneg (grid_mem j).1]
  exact (grid_mem j).2

lemma grid_sub (i j : Fin L) : |grid i-grid j| ≤ 1 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [(grid_mem i).1,(grid_mem j).1,(grid_mem i).2,(grid_mem j).2]

lemma grid_gap {i j : Fin L} (h : i ≠ j) : 1 ≤ (L:ℝ) * |grid i - grid j| := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [grid,grid,← sub_div,abs_div,abs_of_pos hl,mul_div_cancel₀ _ hl.ne']
  have hh := Fin.val_ne_of_ne h
  rcases lt_or_gt_of_ne hh with ht|ht
  · have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast ht
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast ht
    exact le_trans (by linarith) (le_abs_self _)

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {x v : Sample}
    (P : CoreProblem u I M J) (h : Size u r J)

lemma level_linear (u : ℝ) (I : Finset ℤ) (x v : Sample) (t : ℝ) (i : Config I) :
    classicalLevels u I (line u x v t) i =
    classicalLevels u I x i + u^(-600:ℤ) * t * classicalLevels u I v i := by
  have he := congrArg (fun A : Op I => A i i) (field_linear I x v (u^(-600:ℤ)*t))
  simp only [fieldOp,realDiag,Matrix.add_apply,Matrix.smul_apply,diagonal_apply_eq,
    smul_eq_mul,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_inj] at he
  unfold classicalLevels line shiftBy
  rw [he]
  ring

include h

lemma direction_gap (hv : Direction u I J v) {i j : Config I} (hij : i ≠ j) :
    u^(-8:ℤ) ≤ |classicalLevels u I v i-classicalLevels u I v j| := by
  rw [classicalLevels,classicalLevels,← mul_sub,abs_mul,abs_of_pos (scale_pos h)]
  exact (show u^(-8:ℤ) = scale u * u^(-4:ℤ) by
    rw [scale,← zpow_add₀ h.pos.ne']; rfl).le.trans
      (mul_le_mul_of_nonneg_left (hv.2 _ _ hij) (scale_pos h).le)

lemma grid_clean (x : Sample) (hv : Direction u I J v) (hL : (L:ℝ) ≤ u^(3:ℤ))
    (i j : Config I) (hij : i ≠ j) (a b : Fin L)
    (ha : |classicalLevels u I (line u x v (grid a)) i -
        classicalLevels u I (line u x v (grid a)) j| < u^(-620:ℤ))
    (hb : |classicalLevels u I (line u x v (grid b)) i -
        classicalLevels u I (line u x v (grid b)) j| < u^(-620:ℤ)) : a = b := by
  by_contra hn
  have hg : u^(-3:ℤ) ≤ |grid a - grid b| := by
    rw [show (-3:ℤ) = -(3:ℤ) from rfl,zpow_neg,← one_div,div_le_iff₀' (h.zpos _)]
    exact (grid_gap hn).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))
  have he := mul_le_mul_of_nonneg_left (mul_le_mul hg (direction_gap h hv hij)
    (h.zpos _).le (abs_nonneg _)) (h.zpos (-600)).le
  rw [← zpow_add₀ h.pos.ne',← zpow_add₀ h.pos.ne',← abs_mul,
    ← abs_of_pos (h.zpos (-600)),← abs_mul] at he
  rw [level_linear,level_linear,abs_lt] at ha hb
  have h' := h.raise (by linarith [h.big] : 2 ≤ u) (by decide : (-620:ℤ) < -600+(-3 + -8))
  rw [abs_eq_max_neg] at he
  rcases le_max_iff.mp he with he | he <;> linarith

include P in
lemma anchor_point (x : Sample) (hv : Direction u I J v) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ i j : Config I, i ≠ j →
      u^(-620:ℤ) ≤ |classicalLevels u I (line u x v t) i -
        classicalLevels u I (line u x v t) j| := by
  let L := Fintype.card (Config I × Config I) + 1
  have hL : (L:ℝ) ≤ u^(3:ℤ) := by
    have hh := (h.dim_le P.left_subset).trans_eq (zpow_one u).symm
    unfold L
    rw [Fintype.card_prod,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    have hm := h.mult (by unfold dim; positivity) hh hh (by decide : (1:ℤ)+1 ≤ 2)
    exact h.add_le hm (zpow_zero u).ge (by decide) (by decide)
  let bad := fun (p : Config I × Config I) (a : Fin L) =>
    p.1 ≠ p.2 ∧ |classicalLevels u I (line u x v (grid a)) p.1 -
        classicalLevels u I (line u x v (grid a)) p.2| < u^(-620:ℤ)
  by_contra! hn
  have hc : (univ : Finset (Fin L)).card ≤ dim (Config I × Config I)*1 := by
    apply count_union _ bad
    · intro a _
      obtain ⟨i,j,hij,hh⟩ := hn (grid a) (grid_abs a)
      exact ⟨(i,j),hij,hh⟩
    · intro p T _ ht
      suffices T.card ≤ 1 by exact_mod_cast this
      exact card_le_one.mpr fun a ha b hb =>
        grid_clean h x hv hL p.1 p.2 (ht a ha).1 a b (ht a ha).2 (ht b hb).2
  rw [card_univ,Fintype.card_fin,mul_one] at hc
  unfold L dim at hc
  norm_num at hc

end CoreProblem

end Rotation

end Mbl.Heisenberg
