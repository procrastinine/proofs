import Kpz.ThermalCurrent.VertexLaurentNoise

/-!
# Propagation of the two leading Taylor coefficients

The linear coefficient is controlled before taking expectation. For
the quadratic coefficient we only need the expectation. This distinction
lets the product rule work with fresh matrices that do not commute.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

variable {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {X Y Z : Family (Pair α β)} {ε : Scale I}

variable {τ : Scale I} {J : Noise τ β N} {P Q : Data α N}

structure Jet (B : ∀ i, Series (α i) d) (J : Noise τ β N) (k : ℕ)
    (P : Data α N) (X : Family (Pair α β)) : Prop where
  val : Homogeneous B τ k 0 (left β P.val)
  linear : Homogeneous B τ k 1 (J.first P)
  shift : Homogeneous B τ k 2 (X-left β P.val-J.first P)
  drift : Homogeneous B τ k 3 (expect X-left β P.val-J.second P)

namespace Jet

lemma change (hx : Jet B J k P X) : Homogeneous B τ k 1 (X-left β P.val) := by
  simpa only [sub_add_cancel] using (hx.shift.weaken (by decide : 1 ≤ 2)).add hx.linear

lemma full (hx : Jet B J k P X) : Homogeneous B τ k 0 X := by
  simpa only [sub_add_cancel] using (hx.change.weaken (by decide : 0 ≤ 1)).add hx.val

lemma adj (hx : Jet B J k P X) : Jet B J k P.adj (dagger X) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Data.adj,left_star] using hx.val.star
  · rw [J.first_adj]
    exact hx.linear.star
  · rw [J.first_adj]
    simpa only [Data.adj,dagger_sub,left_star] using hx.shift.star
  · rw [J.second_adj,expect_dagger]
    simpa only [Data.adj,dagger_sub,left_star] using hx.drift.star

private lemma shift_prod (A B X Y U V : Family (Pair α β)) :
    X*Y-A*B-(U*B+A*V) = (X-A-U)*B+A*(Y-B-V)+(X-A)*(Y-B) := by
  noncomm_ring

private lemma drift_prod (A B : Family α) (X Y U V U' V' : Family (Pair α β)) :
    expect (X*Y)-left β A*left β B-
      (U'*left β B + left β A*V' + expect (U*V)) =
    (expect X-left β A-U')*left β B+left β A*(expect Y-left β B-V')+
      expect ((X-left β A-U)*(Y-left β B)+U*(Y-left β B-V)) := by
  rw [show (X-left β A-U)*(Y-left β B)+U*(Y-left β B-V) =
      X*Y - X*left β B - left β A*Y + left β A*left β B - U*V by noncomm_ring]
  rw [map_sub,map_add,map_sub,map_sub,expect_right,expect_left,expect_left,expect_old]
  noncomm_ring

lemma prod (hx : Jet B J k P X) (hy : Jet B J l Q Y) :
    Jet B J (k+l) (P.prod Q) (X*Y) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [Data.prod,map_mul]
    exact hx.val.product hy.val
  · rw [J.first_mul]
    exact (hx.linear.product hy.val).add (hx.val.product hy.linear)
  · rw [J.first_mul,show (P.prod Q).val = P.val*Q.val from rfl,map_mul,shift_prod]
    exact ((hx.shift.product hy.val).add (hx.val.product hy.shift)).add
      (hx.change.product hy.change)
  · rw [J.second_mul,show (P.prod Q).val = P.val*Q.val from rfl,map_mul (left β),drift_prod]
    exact ((hx.drift.product hy.val).add (hx.val.product hy.drift)).add
      (((hx.shift.product hy.change).add (hx.linear.product hy.shift)).expectation)

end Jet
end Kpz.ThermalCurrent.Laurent
