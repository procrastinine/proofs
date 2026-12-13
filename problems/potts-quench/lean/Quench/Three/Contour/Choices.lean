module

public import Quench.Three.Contour.Recurrence

/-!
# Independence of endpoint logarithms

In the change of the sum of dilogarithms the idle terms contribute
zero. After subtracting the two action values and the quadratic term,
only a pairing of two branch differences remains.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

namespace Recurrence.Chart

variable {ι : Type*} [Fintype ι] {R : Recurrence ι} (H : R.Chart) {z : ℂ}

variable {A P M A' P' M' : ι → ℂ}

theorem terms_change (hz : z ∈ H.overlap)
    (h : R.Logs z A P M) (h' : R.Logs z A' P' M') :
    R.terms z A' P' M' = R.terms z A P M +
      res (R.graph.dot ((P'+M')-(P+M)) A) := by
  have he : R.graph.dot ((P'+M')-(P+M)) A =
      ∑ i ∈ R.active, ((P' i+M' i)-(P i+M i))*R.graph.around A i := by
    simp only [Bonds.dot,Pi.sub_apply,Pi.add_apply]
    symm
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    rw [h'.idle i hi,h.idle i hi,sub_self,zero_mul]
  rw [he,map_sum,Recurrence.terms,Recurrence.terms,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨ha,hb⟩ := H.exp_terms hz h i hi
  obtain ⟨ha',hb'⟩ := H.exp_terms hz h' i hi
  exact J_change ha hb ha' hb'

theorem action_change (hz : z ∈ H.U)
    {A B A' B' : ι → ℂ} (ha : ∀ i, exp (A i) = R.field i z)
    (hb : ∀ i, exp (B i) = R.minus i z) (hb' : ∀ i, exp (B' i) = R.minus i z) :
    H.action z A' B' = H.action z A B + res (R.graph.dot (A'-A) B') :=
  R.graph.action_change H.F H.G H.base hz ha hb hb'

theorem choices (hz : z ∈ H.overlap)
    (h : R.Logs z A P M) (h' : R.Logs z A' P' M') :
    H.value z A' P' M' = H.value z A P M := by
  have hc := R.graph.dot_change
    (fun i => (h'.plus i).trans (h.plus i).symm)
    (fun i => (h'.center i).trans (h.center i).symm)
  rw [Bonds.dot_sub_right,map_sub,sub_eq_zero] at hc
  rw [value,value,H.terms_change hz h h',
    H.action_change hz.1 h.center h.minus h'.minus,
    H.action_change hz.2 h.plus (exp_positive h) (exp_positive h'),
    hc,R.graph.dot_comm (A'-A) M']
  simp only [Bonds.dot_sub_left,Bonds.dot_sub_right,Bonds.dot_add_left,map_add,map_sub]
  abel

end Recurrence.Chart

end Quench.Potts.Contour
end
