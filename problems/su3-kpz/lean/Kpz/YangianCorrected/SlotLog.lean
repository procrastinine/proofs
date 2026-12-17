import Kpz.YangianCorrected.SlotMoment

/-!
# First logarithmic terms on an arbitrary symmetric auxiliary space
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric

open PowerSeries Fundamental Kpz.Lax

variable {s : ℕ} {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
variable {q j : Triple A} {M : ℕ → Block A}

open Conjugation Finset
namespace Slots

variable {D : Type*} [Ring D] [Algebra ℂ D]
    {κ : B →ₗ[ℂ] D} {E : B} {R : Slots A B s}


lemma sum_labels (s : ℕ) : ∑ i : Fin s, label i = 0 := by
  have he : ∑ i : Fin s, label (Fin.revPerm i) = -∑ i : Fin s, label i := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [label_rev]
    simp [label]
  rw [Equiv.sum_comp Fin.revPerm label] at he
  linear_combination (1/2 : ℂ) * he

lemma shift_zero (h : R.Projects E) (hk : Corner κ E) (hs : 0 < s) (a : Block A) :
    ∑ i : Fin s, (lead s ^ 2 * (4 * label i)) • κ (R.put i a) = 0 := by
  let k : Fin s := ⟨0,hs⟩
  have he (i : Fin s) : κ (R.put i a) = κ (R.put k a) := h.common hk i k _
  simp_rw [he]
  rw [← sum_smul,← mul_sum,← mul_sum,sum_labels,mul_zero,mul_zero,zero_smul]

lemma whole_base (R : Slots A B s) (hm : M 0 = 1) : coeff 0 (R.whole M) = 1 := by
  simp only [whole,product,List.ofFn_eq_map]
  exact product_base (fun i => R.factor_base hm i (label i)) _

lemma whole_first (R : Slots A B s) (hs : 0 < s) (hm : M 0 = 1) :
    coeff 1 (R.whole M) = lead s • ∑ i, R.put i (M 1) := by
  simp only [whole,product,List.ofFn_eq_map]
  rw [product_one (fun i => R.factor_base hm i (label i))]
  simp only [← List.ofFn_eq_map,List.sum_ofFn,R.factor_first hs,smul_sum]

lemma whole_second (h : R.Projects E) (hk : Corner κ E) (hs : 0 < s)
    (hm : Solution q j M) :
    secondLog (compress κ (R.whole M)) =
      lead s ^ 2 • κ (∑ i, R.put i (2 * M 2 - M 1 * M 1)) := by
  rw [hk.compress_log _ (h.fixes hm hs),whole,product,List.ofFn_eq_map,
    product_log (fun i => R.factor_base hm.base i (label i)) (h.ordered_pair hk hs M)]
  simp only [← List.ofFn_eq_map,List.sum_ofFn,R.factor_second hs,map_add,map_smul,
    sum_add_distrib,shift_zero h hk hs,add_zero,map_sum,smul_sum]

def combined (R : Slots A B s) (κ : B →ₗ[ℂ] D) (a : Triple A) :=
  κ (∑ i, R.put i (symbol a))

theorem projected_symbol (h : R.Projects E) (hk : Corner κ E) (hs : 0 < s)
    (hm : Solution q j M) (hj : Covariant q j) :
    coeff 0 (compress κ (R.whole M)) = 1 ∧
    coeff 1 (compress κ (R.whole M)) = -lead s • R.combined κ q ∧
    secondLog (compress κ (R.whole M)) = (-(lead s ^ 2 * 2)) • R.combined κ j := by
  refine ⟨?_,?_,?_⟩
  · rw [compress,coeff_mk,R.whole_base hm.base,hk.one]
  · simp only [compress,coeff_mk,R.whole_first hs hm.base,hm.first_symbol,
      map_neg,sum_neg_distrib,map_smul,smul_neg,neg_smul,combined]
  · rw [whole_second h hk hs hm,hm.second_symbol hj]
    simp only [two_mul,map_neg,map_add,sum_neg_distrib,sum_add_distrib,combined,
      neg_smul,smul_neg]
    module

end Slots
end Kpz.Yangian.Corrected.Symmetric
