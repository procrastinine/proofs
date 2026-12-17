import Kpz.YangianCorrected.TrialFusion

/-!
# Differentiating two end shifts

Suppose two paths agree at the origin and their derivatives add to
the time commutator there. This relation passes to polynomials in the
paths and to linear maps intertwining the commutator actions.
-/
noncomputable section
namespace Kpz.Yangian.Corrected
open Finset

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedRing B] [NormedAlgebra ℂ B]

structure TwoEnds (H : A) (f g : ℂ → A) : Prop where
  same : f 0 = g 0
  lhs : DifferentiableAt ℂ f 0
  rhs : DifferentiableAt ℂ g 0
  law : deriv f 0 + deriv g 0 = H * f 0 - f 0 * H

namespace TwoEnds
variable {H : A} {f g u v : ℂ → A}

lemma intro {x y : A} (e : f 0 = g 0) (h : HasDerivAt f x 0)
    (k : HasDerivAt g y 0) (r : x + y = H * f 0 - f 0 * H) : TwoEnds H f g :=
  ⟨e,h.differentiableAt,k.differentiableAt,by rw [h.deriv,k.deriv,r]⟩

lemma fixed {X : A} (h : Commute H X) : TwoEnds H (fun _ => X) (fun _ => X) :=
  intro rfl (hasDerivAt_const ..) (hasDerivAt_const ..) (by rw [zero_add,h.eq,sub_self])

lemma zero : TwoEnds H (fun _ => 0) (fun _ => 0) := fixed (Commute.zero_right _)
lemma one : TwoEnds H (fun _ => 1) (fun _ => 1) := fixed (Commute.one_right _)

lemma add (a : TwoEnds H f g) (b : TwoEnds H u v) :
    TwoEnds H (fun z => f z + u z) (fun z => g z + v z) := by
  refine intro (by rw [a.same,b.same]) (a.lhs.hasDerivAt.add b.lhs.hasDerivAt)
    (a.rhs.hasDerivAt.add b.rhs.hasDerivAt) ?_
  rw [add_add_add_comm,a.law,b.law]
  noncomm_ring

lemma sub (a : TwoEnds H f g) (b : TwoEnds H u v) :
    TwoEnds H (fun z => f z - u z) (fun z => g z - v z) := by
  refine intro (by rw [a.same,b.same]) (a.lhs.hasDerivAt.sub b.lhs.hasDerivAt)
    (a.rhs.hasDerivAt.sub b.rhs.hasDerivAt) ?_
  rw [sub_add_sub_comm,a.law,b.law]
  noncomm_ring

lemma neg (a : TwoEnds H f g) :
    TwoEnds H (fun z => -f z) (fun z => -g z) := by
  simpa only [zero_sub] using TwoEnds.zero.sub a

lemma smul (a : TwoEnds H f g) (c : ℂ) :
    TwoEnds H (fun z => c • f z) (fun z => c • g z) := by
  refine intro (by rw [a.same]) (a.lhs.hasDerivAt.const_smul c)
    (a.rhs.hasDerivAt.const_smul c) ?_
  rw [← smul_add,a.law,smul_sub,smul_mul_assoc,mul_smul_comm]

lemma mul (a : TwoEnds H f g) (b : TwoEnds H u v) :
    TwoEnds H (fun z => f z * u z) (fun z => g z * v z) := by
  refine intro (by rw [a.same,b.same]) (a.lhs.hasDerivAt.mul b.lhs.hasDerivAt)
    (a.rhs.hasDerivAt.mul b.rhs.hasDerivAt) ?_
  rw [← a.same,← b.same,add_add_add_comm,← add_mul,← mul_add,a.law,b.law]
  noncomm_ring

lemma map {K : B} (a : TwoEnds H f g) (F : A →L[ℂ] B)
    (h : ∀ X, F (H * X - X * H) = K * F X - F X * K) :
    TwoEnds K (fun z => F (f z)) (fun z => F (g z)) := by
  refine intro (by rw [a.same])
    (F.hasFDerivAt.comp_hasDerivAt 0 a.lhs.hasDerivAt)
    (F.hasFDerivAt.comp_hasDerivAt 0 a.rhs.hasDerivAt) ?_
  rw [← map_add,a.law,h]

lemma sum {ι : Type*} {f g : ℂ → ι → A} {s : Finset ι}
    (h : ∀ i ∈ s, TwoEnds H (fun z => f z i) (fun z => g z i)) :
    TwoEnds H (fun z => ∑ i ∈ s, f z i) (fun z => ∑ i ∈ s, g z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

end TwoEnds
end Kpz.Yangian.Corrected

