import Kpz.Profile.ScatterGaugeChain

/-!
# The average over spatial cuts

Both words use the same reference frame, the mean of their spatial
suffixes. Its coefficients on an extra entry are fixed throughout
the observed chain.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Chain
open Scatter Cut

variable {d n j : ℕ} [NeZero d] {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {R K ε N s : ℝ}

variable [NeZero j] (b : α → Bool) (t : Bool)

def reference (β : Type) [Fintype β] [DecidableEq β] (j : ℕ)
    (b : α → Bool) (t : Bool) (x : Index α β j) :=
  (∑ i : Fin j, inList (tail β j b t i) x)/(j:ℝ)

lemma reference_right (a : α) :
    reference β j b t (Sum.inr a) = if b a = t then 1 else 0 := by
  simp [reference,inList,tail]
  split <;> simp [NeZero.ne j]

lemma after_right (x : Fin j × β) (a : α) :
    Sum.inr a ∈ after (Sum.inl x) (word β j b t) ↔ b a = t := by
  have hx : Sum.inl x ∈ region α β (List.finRange j) := by simp
  have ha : Sum.inr a ∉ after (Sum.inl x) (region α β (List.finRange j)) :=
    fun h => not_mem_region _ _ (after_mem h)
  rw [word,List.append_assoc,after_skip (not_mem_flank _ _ _),after_append hx]
  simp only [List.mem_append,ha,false_or,mem_flank]

theorem reference_cut :
    CutWeights (word β j b t) (Sum.inl : Fin j × β → Index α β j) (reference β j b t) := by
  refine ⟨word_nodup b t,Sum.inl_injective,?_,?_⟩
  · intro x
    have hj : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne j)
    refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ => ?_)) hj.le,
      (div_le_iff₀ hj).mpr ?_⟩
    · unfold inList
      split <;> simp
    rw [one_mul]
    calc
      _ ≤ ∑ _ : Fin j, (1:ℝ) := Finset.sum_le_sum fun i _ => by
        unfold inList;split <;> simp
      _ = _ := by simp
  · rintro x (y|a) hy
    · exact False.elim (hy ⟨y,rfl⟩)
    rw [reference_right,inList]
    simp only [after_right]

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] (X : Index α β j → E)

lemma reference_mix :
    mix (reference β j b t) X =
      (j:ℝ)⁻¹ • ∑ i : Fin j, ((tail β j b t i).map X).sum := by
  simp_rw [← mix_inList (tail_nodup b t _)]
  unfold mix reference
  rw [Finset.sum_comm]
  simp only [div_eq_inv_mul,mul_smul,Finset.sum_smul,Finset.smul_sum]

lemma block_sum (i : Fin j) :
    ((tail β j b t i).map X).sum - ((tail β j b t (i.val+1)).map X).sum =
      ∑ x : β, X (Sum.inl (i,x)) := by
  rw [next,List.map_append,List.sum_append,add_sub_cancel_right,block,List.map_map,
    Finset.sum_map_toList]
  rfl

end Kpz.Profile.Gauge.Chain
