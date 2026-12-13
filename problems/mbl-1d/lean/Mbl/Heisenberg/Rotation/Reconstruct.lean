module

public import Mbl.Heisenberg.Rotation.Increment

/-!
# Recombining the auxiliary products

Summing over endpoint flags recovers the differences of the diagonal
entries. At a fixed rectangle only the principal shift remains. Hence
the same backward difference multiplies every term contributing to a
given matrix entry, independently of the tree that produced it.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Pool

open Finset Matrix Mbl.Memory
open scoped Classical

variable {b : Grid} {I J : Span} {a U V : Pool b} {d : Data b} {F : Corrections b}
  {W T K Q : ℝ} {X Y : Tree b} {ω : Sample} {q : ℕ} {A : Family b q}

lemma packet_shift (h : Y ∈ a.packet I J X) : Y.shift = X.shift := by
  unfold packet at h
  split at h
  · rw [mem_singleton] at h
    subst Y
    rfl
  · obtain ⟨_,_,rfl⟩ := mem_image.mp h
    rfl
  · obtain ⟨_,_,rfl⟩ := mem_image.mp h
    rfl

private lemma sum_signed (a : Pool b) (I J : Span) (z : ℤ) (X : Tree b)
    (d : Data b) (F : Corrections b) (ω : Sample) (s : Config b.volume) :
    ∑ p ∈ a.hits I J z ×ˢ (univ : Finset Bool),
      Tree.signed p.2 (p.1.scalar d F ω (X.endpoint s p.2)) =
      (a.jump I J z d F ω s (xor s X.shift) : ℂ) := by
  rw [sum_product,jump,Complex.ofReal_sum]
  refine sum_congr rfl fun Y _ => ?_
  rw [Fintype.sum_bool]
  simp [Tree.signed,Tree.endpoint,change,sub_eq_add_neg,add_comm]

theorem packet_sum (a : Pool b) (I J : Span) (X : Tree b) (d : Data b)
    (F : Corrections b) (ω : Sample) (s : Config b.volume) :
    ∑ Y ∈ a.packet I J X, Y.scalar d F ω s =
      (a.increment I J X d F ω s : ℂ) * X.scalar d F ω s := by
  unfold packet increment
  cases Span.mode b I J
  · rw [sum_singleton,Tree.scalar]
  · rw [sum_image]
    · simp only [Tree.scalar]
      rw [← mul_sum,sum_signed,Complex.ofReal_mul]
      ring
    · rintro ⟨Y,t⟩ _ ⟨Z,u⟩ _ he
      simpa using he
  · rw [sum_image]
    · rw [sum_product]
      simp only [Tree.scalar,← mul_sum]
      rw [← sum_mul,← mul_sum,sum_signed,sum_signed,Complex.ofReal_mul,Complex.ofReal_mul]
      ring
    · rintro ⟨⟨Y,t⟩,⟨Z,u⟩⟩ _ ⟨⟨Y',t'⟩,⟨Z',u'⟩⟩ _ he
      simp only [Tree.inv2.injEq] at he
      simp only [Prod.mk.injEq]
      tauto

lemma packet_apply (hd : Prepared d W T K Q) (ha : a.Auxiliary)
    (hx : Success A d (a.corrections d) K b.full ω)
    (hv : X.Valid) (ht : Tree.Target I X) (hj : J ∈ Span.panels b I)
    (s t : Config b.volume) :
    (a.packet I J X).op d (a.corrections d) ω s t =
      (Span.diff b I J
        (fun L => (localGap d (a.corrections d) ω I.len s t L)⁻¹) : ℂ) *
      X.op d (a.corrections d) ω s t := by
  rw [op,Matrix.sum_apply,Tree.op_apply]
  by_cases he : xor s X.shift = t
  · subst t
    rw [ite_eq_left rfl,← increment_eq hd ha hx hv ht hj s,← packet_sum]
    refine sum_congr rfl fun Y hy => ?_
    rw [Tree.op_apply,packet_shift hy,ite_eq_left rfl]
  rw [ite_eq_right he,mul_zero]
  refine sum_eq_zero fun Y hy => ?_
  rw [Tree.op_apply,packet_shift hy,ite_eq_right he]

lemma layer_apply (hd : Prepared d W T K Q) (ha : a.Auxiliary)
    (hx : Success A d (a.corrections d) K b.full ω)
    (hv : ∀ X ∈ U, X.Valid) (ht : ∀ X ∈ U, Tree.Target I X) (hj : J ∈ Span.panels b I)
    (s t : Config b.volume) :
    (a.layer I J U).op d (a.corrections d) ω s t =
      (Span.diff b I J
        (fun L => (localGap d (a.corrections d) ω I.len s t L)⁻¹) : ℂ) *
      U.op d (a.corrections d) ω s t := by
  rw [op,layer,sum_biUnion (a.packets_disjoint I J U),Matrix.sum_apply,op,
    Matrix.sum_apply,mul_sum]
  exact sum_congr rfl fun X hX => packet_apply hd ha hx (hv X hX) (ht X hX) hj s t

lemma layer_skew (hd : Prepared d W T K Q) (ha : a.Auxiliary)
    (hx : Success A d (a.corrections d) K b.full ω)
    (hv : ∀ X ∈ U, X.Valid) (ht : ∀ X ∈ U, Tree.Target I X)
    (he : U.Hermitian d (a.corrections d) ω) (hj : J ∈ Span.panels b I) :
    star ((a.layer I J U).op d (a.corrections d) ω) =
      -(a.layer I J U).op d (a.corrections d) ω := by
  ext s t
  rw [Matrix.star_apply,Matrix.neg_apply,layer_apply hd ha hx hv ht hj,
    layer_apply hd ha hx hv ht hj,localGap_diff_swap,star_mul,← Matrix.star_apply,
    show star _ = _ from he.op]
  simp [mul_comm]

lemma generators_weighted (a : Pool b) (U : Pool b) (I : Span) (f : Span → ℝ) :
    (a.generators I U).weighted d F ω f =
      ∑ J ∈ Span.panels b I, f J • (a.layer I J U).op d F ω := by
  rw [weighted,generators,sum_biUnion (a.layers_disjoint I U)]
  refine sum_congr rfl fun J _ => ?_
  rw [op,smul_sum]
  exact sum_congr rfl fun Y hy => by rw [layer_span hy]

theorem generators_skew (hd : Prepared d W T K Q) (ha : a.Auxiliary)
    (hx : Success A d (a.corrections d) K b.full ω)
    (hv : ∀ X ∈ U, X.Valid) (ht : ∀ X ∈ U, Tree.Target I X)
    (he : U.Hermitian d (a.corrections d) ω) :
    (a.generators I U).Skew d (a.corrections d) ω := by
  intro f
  rw [generators_weighted,star_sum,← sum_neg_distrib]
  refine sum_congr rfl fun J hj => ?_
  rw [star_smul,star_trivial,layer_skew hd ha hx hv ht he hj,smul_neg]

lemma generators_apply (hd : Prepared d W T K Q) (ha : a.Auxiliary)
    (hx : Success A d (a.corrections d) K b.full ω)
    (hv : ∀ X ∈ U, X.Valid) (ht : ∀ X ∈ U, Tree.Target I X) (s t : Config b.volume) :
    (a.generators I U).op d (a.corrections d) ω s t =
      ((localGap d (a.corrections d) ω I.len s t (I.outer b))⁻¹ : ℝ) *
      U.op d (a.corrections d) ω s t := by
  rw [op,generators,sum_biUnion (a.layers_disjoint I U),Matrix.sum_apply]
  let G (L : Span) := (localGap d (a.corrections d) ω I.len s t L)⁻¹
  change _ = (G (I.outer b) : ℂ) * _
  rw [← Span.telescope b I G,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun J hJ => layer_apply hd ha hx hv ht hJ s t

private lemma inverse_cancel (a b : ℝ) (z : ℂ) (hn : a-b ≠ 0) :
    (((a-b)⁻¹ : ℝ) : ℂ) * z * b - a * ((((a-b)⁻¹ : ℝ) : ℂ) * z) = -z := by
  have hn' : (a:ℂ)-b ≠ 0 := by exact_mod_cast hn
  rw [Complex.ofReal_inv,Complex.ofReal_sub]
  field_simp
  ring

/-- Exact cancellation of the off-diagonal terms, despite assigning
the inverse to a sum of many different intervals. -/
theorem generators_bracket (hd : Prepared d W T K Q) (ha : a.Auxiliary)
    (hx : Success A d (a.corrections d) K b.full ω)
    (hv : ∀ X ∈ U, X.Valid) (ht : ∀ X ∈ U, Tree.Target I X) :
    bracket ((a.generators I U).op d (a.corrections d) ω)
      (levelOp d (a.corrections d) ω I.len) = -U.op d (a.corrections d) ω := by
  have hf := ha.local_corrections hd
  ext s t
  rw [bracket,levelOp,realDiag,Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_diagonal,
    Matrix.diagonal_mul,generators_apply hd ha hx hv ht]
  by_cases hz : U.op d (a.corrections d) ω s t = 0
  · simp [hz]
  rw [op,Matrix.sum_apply] at hz
  obtain ⟨X,hX,he⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hv' := hv X hX
  obtain ⟨hspan,hchange⟩ := ht X hX
  have he' : xor s X.shift = t := by
    by_contra h
    exact he (by simp [Tree.op_apply,h])
  subst t
  have hδ : active b X.shift ⊆ I.cells := hspan ▸ hv'.supported
  have hi : I.Valid b := hspan ▸ hv'.span
  have hj : I.outer b ∈ Span.panels b I :=
    Span.mem_panels.mpr ⟨Span.base_outer _ _,Span.Within.refl _⟩
  have hn := localGap_nonzero hd hf hx hi hδ hchange hj s
  rw [localGap_outer d hf hδ] at hn ⊢
  exact inverse_cancel _ _ _ hn

end Mbl.Heisenberg.Rotation.Pool
