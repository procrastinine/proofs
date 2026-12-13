module

public import Mbl.Heisenberg.Assembly.Regularity

/-!
# Cost of changing fields on overlapping windows

A site is read by at most two cores, regardless of the length of the
chain. When estimating a gap, field variations in a core and variations
of a single middle spin must keep their different coefficients.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator


def variation (S : Finset ℤ) (x y : Sample) := ∑ z ∈ S, |x z - y z|

lemma variation_nonneg (S : Finset ℤ) (x y : Sample) : 0 ≤ variation S x y :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma variation_mono {S T : Finset ℤ} (x y : Sample) (h : S ⊆ T) :
    variation S x y ≤ variation T x y :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => abs_nonneg _)

lemma variation_union (S T : Finset ℤ) (x y : Sample) :
    variation (S ∪ T) x y ≤ variation S x y + variation T x y := by
  exact (le_add_of_nonneg_right (variation_nonneg (S ∩ T) x y)).trans_eq sum_union_inter

def localVariation (b : Grid) (S : Finset ℤ) (x y : Sample) (l : ℤ) :=
  variation (S ∩ b.span (l-1) l) x y

lemma localVariation_nonneg (b : Grid) (S : Finset ℤ) (x y : Sample) (l : ℤ) :
    0 ≤ localVariation b S x y l := variation_nonneg _ _ _

lemma overlap_cost (b : Grid) (S : Finset ℤ) (x y : Sample) :
    ∑ l ∈ b.cells, localVariation b S x y l ≤ 2 * variation S x y := by
  have he (l : ℤ) : localVariation b S x y l =
      ∑ z ∈ S, if z ∈ b.span (l-1) l then |x z-y z| else 0 := by
    rw [localVariation,variation,← sum_filter,filter_mem_eq_inter]
  simp only [he]
  rw [sum_comm,variation,Finset.mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hs : b.cells.filter (fun l => z ∈ b.span (l-1) l) ⊆ {b.cell z,b.cell z+1} := by
    intro l hl
    obtain ⟨_,ha,hb⟩ := b.mem_span.mp (mem_filter.mp hl).2
    simp only [mem_insert,mem_singleton]
    omega
  have hc := card_le_card hs
  rw [card_insert_of_notMem (by simp),card_singleton] at hc
  exact_mod_cast hc

def charge (b : Grid) (u : ℝ) (S T : Finset ℤ) (x y : Sample) (l : ℤ) :=
  5*u^4 * localVariation b S x y l + 2*(u^4)⁻¹ * localVariation b T x y l

lemma charge_nonneg (b : Grid) (u : ℝ) (S T : Finset ℤ) (x y : Sample) (l : ℤ) :
    0 ≤ charge b u S T x y l := by
  have := localVariation_nonneg b S x y l
  have := localVariation_nonneg b T x y l
  unfold charge
  positivity

lemma charge_sum (b : Grid) (u : ℝ) (S T : Finset ℤ) (x y : Sample) :
    ∑ l ∈ b.cells, charge b u S T x y l ≤
      10*u^4 * variation S x y + 4*(u^4)⁻¹ * variation T x y := by
  simp only [charge,sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (overlap_cost b S x y) (by positivity : 0 ≤ 5*u^4))
    (mul_le_mul_of_nonneg_left (overlap_cost b T x y) (by positivity : 0 ≤ 2*(u^4)⁻¹))).trans ?_
  exact le_of_eq (by ring)

lemma gap_estimate {a b c d L : ℝ} (h : |a-c| ≤ L) (h' : |b-d| ≤ L) :
    |(a-b)-(c-d)| ≤ 2*L := by
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add h h')

lemma gap_part {a b c : ℝ} (h : c = a+b) : |a| ≤ |c| + |b| := by
  rw [h]
  exact (show |a| = |a+b-b| by rw [add_sub_cancel_right]).trans_le (abs_sub _ _)

lemma gap_component (S : Finset ℤ) (l : ℤ) (hl : l ∈ S) (f : ℤ → ℝ) :
    |f l| ≤ |∑ z ∈ S, f z| + ∑ z ∈ S.erase l, |f z| := by
  have he := (add_sum_erase S f hl).symm
  exact (gap_part he).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))

end Mbl.Heisenberg.Rotation.Windows
