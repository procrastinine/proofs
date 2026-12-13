module

public import Quench.Three.Contour.Kernel

/-!
# Differentiating a pair of factors

The unit terms use a single primitive on the rectangle. A divided
difference gives a holomorphic integrand at either root. When both
factors are linear, the branch-dependent term disappears from the
derivative of the second logarithm.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

namespace Atom

variable {U : Set ℂ} {z o a b : ℂ}

theorem root_deriv {ha : a ∈ U} (hz : z ∈ U) (h : (root a ha).value z ≠ 0) :
    deriv ((root a ha).branch z) z = 1/(z-a) := by
  rw [((root a ha).branch_lifts hz h).hasDeriv.deriv]
  change deriv (fun w => w-a) z / (z-a) = _
  rw [((hasDerivAt_id' z).sub_const a).deriv]

theorem linear_deriv {ha : a ∈ U} {hb : b ∈ U} (hz : z ∈ U) (hab : a ≠ b)
    (h₁ : (root a ha).value z ≠ 0) (h₂ : (root b hb).value z ≠ 0) (o : ℂ) :
    HasLocalDeriv (fun w => kernel o (root a ha) (root b hb) w
      ((root a ha).branch z w) ((root b hb).branch z w))
      ((root a ha).branch z z * deriv ((root b hb).branch z) z) z := by
  let X := fun w => (w-b)/(a-b)
  let A := (root a ha).branch z
  let B := (root b hb).branch z
  have hf : BranchAt (fun w => w-a) A z := (root a ha).branch_lifts hz h₁
  have hg : BranchAt (fun w => w-b) B z := (root b hb).branch_lifts hz h₂
  have hx : BranchAt (fun w => 1-X w) (fun w => A w-log (b-a)) z :=
    ⟨hf.diff.sub_const _, hf.lifts.mono fun _ h => linear_first hab h⟩
  have hy : BranchAt X (fun w => B w-log (a-b)) z :=
    ⟨hg.diff.sub_const _, hg.lifts.mono fun _ h => linear_second hab h⟩
  have hd := (J_deriv hx hy).add (HasLocalDeriv.of_deriv
    (hg.diff.hasDerivAt.const_mul (log (b-a))))
  rw [(hg.diff.hasDerivAt.sub_const (log (a-b))).deriv,
    sub_mul,sub_add_cancel] at hd
  exact hd

theorem kernel_deriv (hU : Rectangular U) (ho : o ∈ U) (hz : z ∈ U)
    {F G : Atom U} (hs : Separate F G) (hF : F.value z ≠ 0) (hG : G.value z ≠ 0) :
    HasLocalDeriv (fun w => kernel o F G w (F.branch z w) (G.branch z w))
      (F.branch z z * deriv (G.branch z) z) z := by
  cases F with
  | unit u hu =>
    cases G with
    | unit v hv =>
      exact HasLocalDeriv.of_deriv (hU.wedge_deriv
        (hu.differentiableOn.mul (hv.differentiableOn.deriv hU.opens)) ho hz)
    | root b hb =>
      have h := (root b hb).branch_lifts hz hG
      have hd := (hU.wedge_deriv (hu.dslope b |>.differentiableOn) ho hz).add
        (h.diff.hasDerivAt.const_mul (u b))
      refine HasLocalDeriv.of_deriv (f := fun w => wedgeIntegral o w (dslope u b) +
        u b * (root b hb).branch z w) ?_
      convert hd using 1
      rw [root_deriv hz hG,dslope_of_ne _ (sub_ne_zero.mp hG),slope_def_field]
      change u z * (1/(z-b)) = _
      ring
  | root a ha =>
    cases G with
    | unit v hv =>
      have h := (root a ha).branch_lifts hz hF
      have hd := (h.diff.hasDerivAt.mul ((hv _ hz).differentiableAt.hasDerivAt.sub_const (v a))).sub
        (hU.wedge_deriv (hv.dslope a |>.differentiableOn) ho hz)
      refine HasLocalDeriv.of_deriv (f := fun w =>
        (root a ha).branch z w * (v w-v a) - wedgeIntegral o w (dslope v a)) ?_
      convert hd using 1
      rw [root_deriv hz hF,dslope_of_ne _ (sub_ne_zero.mp hF),slope_def_field]
      change (root a ha).branch z z * deriv v z = _
      ring
    | root b hb => exact linear_deriv hz (root_separate hs) hF hG o

end Atom

end Quench.Potts.Contour
end
