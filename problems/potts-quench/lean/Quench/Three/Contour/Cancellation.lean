module

public import Quench.Three.Contour.Bonds

/-!
# Cancellation at the zeros of a transfer system

Suppose that whenever a factor vanishes the product at its
neighbors is one. Moving the logarithm of that factor by a period
then changes the sum of the root corrections by a period squared.
This works for repeated roots and arbitrary finite symmetric graphs.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

namespace Bonds

variable {ι : Type*} {U : Set ℂ} {f g : ι → ℂ → ℂ} (S : Bonds ι)
  (F : ∀ i, Factors U (f i)) (G : ∀ i, Factors U (g i)) {z : ℂ}

def correction (i : ι) (z w : ℂ) :=
  ∑ j ∈ S.neighbors i, (F i).correction (G j) ((F i).branches z w - (F i).principal w)

theorem cancel_atom (h : S.ZeroRule U f g) (i : ι) (k : (F i).index)
    (z w : ℂ) (he : exp (((F i).entry k).branch z w) = ((F i).entry k).value w) :
    res ((((F i).branches z w - (F i).principal w) k) *
      ∑ j ∈ S.neighbors i, (G j).logValue ((F i).entry k).anchor) = 0 := by
  simp only [Pi.sub_apply,Factors.branches,Factors.principal]
  by_cases hb : ((F i).entry k).branch z w = ((F i).entry k).principal w
  · rw [hb,sub_self,zero_mul,map_zero]
  obtain ⟨hu,hf⟩ := (F i).change_anchor z w hb
  refine res_pair ?_ ?_
  · have hn : ((F i).entry k).value w ≠ 0 := he ▸ exp_ne_zero _
    rw [exp_sub,he,Atom.exp_principal _ hn,div_self hn]
  · rw [exp_sum, ← h i _ hu hf, product]
    exact prod_congr rfl fun j hj => (G j).exp_logValue hu (h.separate hj _ hu hf)

theorem cancel (h : S.ZeroRule U f g) (hz : z ∈ U) (i : ι) (hf : f i z ≠ 0) :
    ∀ᶠ w in 𝓝 z, res (S.correction F G i z w) = 0 := by
  filter_upwards [eventually_all.mpr fun k =>
    (((F i).entry k).branch_lifts hz ((F i).regular hz hf k)).lifts] with w hw
  unfold correction Factors.correction
  rw [sum_comm,map_sum]
  refine sum_eq_zero fun k _ => ?_
  rw [← mul_sum]
  exact S.cancel_atom F G h i k z w (hw k)

variable [Fintype ι]

theorem cancel_all (h : S.ZeroRule U f g) (hz : z ∈ U) (hf : ∀ i, f i z ≠ 0) :
    ∀ᶠ w in 𝓝 z, res (∑ i, S.correction F G i z w) = 0 := by
  filter_upwards [eventually_all.mpr fun i => S.cancel F G h hz i (hf i)] with w hw
  rw [map_sum]
  exact sum_eq_zero fun i _ => hw i

theorem cancel_both (h : S.ZeroRule U f g) (h' : S.ZeroRule U g f) (hz : z ∈ U)
    (hf : ∀ i, f i z ≠ 0) (hg : ∀ i, g i z ≠ 0) :
    ∀ᶠ w in 𝓝 z, res (∑ i, ∑ j ∈ S.neighbors i,
      ((F i).correction (G j) ((F i).branches z w - (F i).principal w) -
      (G j).correction (F i) ((G j).branches z w - (G j).principal w))) = 0 := by
  filter_upwards [S.cancel_all F G h hz hf,S.cancel_all G F h' hz hg] with w hf' hg'
  simp only [sum_sub_distrib, map_sub]
  rw [S.reorder (fun i j => (G j).correction (F i) ((G j).branches z w - (G j).principal w))]
  exact sub_eq_zero.mpr (hf'.trans hg'.symm)

end Bonds

end Quench.Potts.Contour
end
