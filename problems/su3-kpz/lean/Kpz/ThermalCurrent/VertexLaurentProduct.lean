import Kpz.ThermalCurrent.VertexLaurentLeading

/-!
# Combining the gates on a physical interval

For disjoint sites the two orders of inserting a pair of first
derivatives have identical fresh traces. This is enough to propagate
the skew expectation estimate through an arbitrary fixed product.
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

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A D L : Table α ι} {R S T : Table β ι}
    {U W H : Table (Pair α β) ι}

variable {D E : Fin N → Mat ι} {c : I → ℂ}

variable {e : I → ℂ}

namespace Noise

variable (J : Noise τ β N)

lemma lead_add (D E : Fin N → Mat ι) (c e : I → ℂ) :
    J.lead (D+E) (c+e) = J.lead D c + J.lead E e := by
  simp only [lead,symbol,Pi.add_apply,map_add,add_mul,sum_add_distrib,add_smul]
  abel

lemma lead_neg (D : Fin N → Mat ι) (c : I → ℂ) :
    J.lead (-D) (-c) = - J.lead D c := by
  simp only [lead,symbol,Pi.neg_apply,map_neg,neg_mul,sum_neg_distrib,neg_smul,neg_add]

lemma lead_commute (he : ∀ a, Commute (D a) (E a)) (c e : I → ℂ) :
    average (freshTable α (J.lead D c * J.lead E e - J.lead E e * J.lead D c)) = 0 := by
  have hx : (∑ a, fixed α (D a) * (1:Table α ι) * fixed α (E a)) =
      ∑ a, fixed α (E a) * (1:Table α ι) * fixed α (D a) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_one,mul_one,← map_mul,← map_mul,(he a).eq]
  rw [map_sub,map_mul,map_mul,J.lead_shift,← neg_sub, J.lead_shift,map_neg,map_sub]
  have ht := J.pair (1:Table α ι) D E
  have hv := J.pair (1:Table α ι) E D
  rw [map_one,mul_one,hx] at ht
  rw [map_one,mul_one] at hv
  rw [ht,hv,sub_self,neg_zero]

end Noise

namespace Leading

lemma one : Leading B J (0 : Fin N → Mat ι) 1 0 := by
  refine ⟨by simp,by simp,.zero,by simp,?_,?_⟩
  · simp only [sub_self,Noise.lead,Noise.symbol,Pi.zero_apply,map_zero,zero_mul,sum_const_zero,
      zero_smul,zero_add]
    exact .zero
  · refine ⟨0,?_⟩
    simp only [star_one,sub_self,map_zero,zero_smul]
    exact fun _ _ => .zero

lemma adj (hr : Leading B J D R c) (hu : star R * R = 1) :
    Leading B J (-D) (star R) (-c) := by
  refine ⟨by simpa, fun a => by simp [hr.herm],hr.scale.neg,by rw [star_neg,hr.skew],?_,?_⟩
  · have hx := hr.first.adj
    rw [star_sub,star_sub,star_one,J.lead_skew hr.herm hr.skew] at hx
    rwa [J.lead_neg]
  · obtain ⟨z,hz⟩ := hr.asym
    refine ⟨-z,?_⟩
    rw [star_star,show star R - R = -(R-star R) by abel,map_neg,map_neg,neg_smul,← neg_sub']
    exact hz.neg

private lemma swap_estimate (hr : Leading B J D R c) (hs : Leading B J E S e) :
    TableBound τ 3 ((R-1)*(S-1) - J.lead D c * J.lead E e) := by
  rw [show (R-1)*(S-1) - J.lead D c * J.lead E e =
    (R-1-J.lead D c)*(S-1)+J.lead D c*(S-1-J.lead E e) by noncomm_ring]
  exact (hr.first.mul hs.linear).add ((J.lead_bound hr.scale D).mul hs.first)

private lemma skew_mix (hr : Leading B J D R c) (hs : Leading B J E S e)
    (he : ∀ a, Commute (D a) (E a)) :
    Fine B τ 0 3 (average (freshTable α ((R-1)*(S-1) - star ((R-1)*(S-1))))) := by
  have h₁ := hr.swap_estimate hs
  have h₂ := h₁.adj
  rw [star_sub,star_mul (J.lead D c),J.lead_skew hr.herm hr.skew,
    J.lead_skew hs.herm hs.skew,neg_mul, mul_neg,neg_neg] at h₂
  have hx := ((h₁.sub h₂).fresh (B := B)).avg
  rw [sub_sub_sub_comm,map_sub,map_sub,J.lead_commute he c e,sub_zero] at hx
  exact hx

lemma prod (hr : Leading B J D R c) (hs : Leading B J E S e)
    (he : ∀ a, Commute (D a) (E a)) : Leading B J (D+E) (R*S) (c+e) := by
  refine ⟨?_,fun a => by simp [hr.herm,hs.herm],hr.scale.add hs.scale,
    by rw [star_add,hr.skew,hs.skew,neg_add],?_,?_⟩
  · rw [star_mul,mul_assoc,← mul_assoc S,hs.unit,one_mul,hr.unit]
  · rw [J.lead_add,show R*S-1-(J.lead D c+J.lead E e) =
      (R-1-J.lead D c)+(S-1-J.lead E e)+(R-1)*(S-1) by noncomm_ring]
    exact (hr.first.add hs.first).add (hr.linear.mul hs.linear)
  · obtain ⟨z,hz⟩ := hr.asym
    obtain ⟨w,hw⟩ := hs.asym
    refine ⟨z+w,?_⟩
    have hx : R*S-star (R*S) = (R-star R)+(S-star S)+((R-1)*(S-1) - star ((R-1)*(S-1))) := by
      rw [star_mul,star_mul,star_sub,star_sub,star_one]
      noncomm_ring
    rw [hx,map_add,map_add,map_add,map_add,add_smul,add_sub_right_comm,add_sub_add_comm]
    exact (hz.add hw).add (hr.skew_mix hs he)

end Leading
end Kpz.ThermalCurrent.Laurent
