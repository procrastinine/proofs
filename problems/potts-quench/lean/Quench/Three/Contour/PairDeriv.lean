module

public import Quench.Three.Contour.Pair

/-!
# The local derivative of a pairing

Summation first yields the logarithmic integrand for the branches
attached to all factors. An exact endpoint term converts this into
the requested branches of the two full functions.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

namespace Factors

variable {U : Set ℂ} {f g : ℂ → ℂ} (F : Factors U f) (G : Factors U g) {o z : ℂ}

theorem deriv_logBranch (hz : z ∈ U) (h : f z ≠ 0) :
    deriv (F.logBranch z) z = ∑ i, deriv ((F.entry i).branch z) z :=
  deriv_fun_sum (A := fun i => (F.entry i).branch z) fun i _ =>
    ((F.entry i).branch_lifts hz (F.regular hz h i)).diff

theorem raw_deriv (hU : Rectangular U) (ho : o ∈ U) (hz : z ∈ U)
    (h : ∀ z ∈ U, f z = 0 → g z ≠ 0) (hf : f z ≠ 0) (hg : g z ≠ 0) :
    HasLocalDeriv (fun w => F.raw G o w (F.branches z w) (G.branches z w))
      (F.logBranch z z * deriv (G.logBranch z) z) z := by
  rw [G.deriv_logBranch hz hg,logBranch,sum_mul]
  unfold raw branches
  refine HasLocalDeriv.sum ?_
  intro i _
  rw [mul_sum]
  exact HasLocalDeriv.sum fun j _ => Atom.kernel_deriv hU ho hz (F.separate G h i j)
    (F.regular hz hf i) (G.regular hz hg j)

theorem pair_deriv (hU : Rectangular U) (ho : o ∈ U) (hz : z ∈ U)
    (h : ∀ z ∈ U, f z = 0 → g z ≠ 0) {A B : ℂ → ℂ}
    (ha : BranchAt f A z) (hb : BranchAt g B z) :
    HasLocalDeriv (fun w => F.localPair G o z w (A w) (B w)) (A z * deriv B z) z := by
  have h₁ := F.logBranch_lifts hU.opens hz ha.ne
  have h₂ := G.logBranch_lifts hU.opens hz hb.ne
  have hd := (ha.hasDeriv.sub h₁.hasDeriv).mul hb.diff.hasDerivAt
  have ht := (F.raw_deriv G hU ho hz h ha.ne hb.ne).add (HasLocalDeriv.of_deriv hd)
  rw [h₂.hasDeriv.deriv, ← hb.hasDeriv.deriv,sub_self,zero_mul,zero_add,
    Pi.sub_apply,← add_mul,add_sub_cancel] at ht
  exact ht

end Factors

end Quench.Potts.Contour
end
