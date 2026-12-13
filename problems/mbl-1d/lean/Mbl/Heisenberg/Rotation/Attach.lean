module

public import Mbl.Heisenberg.Rotation.Pool
public import Mbl.Heisenberg.Rotation.Polynomial

/-!
# Expanding a commutator

A commutator can be omitted if neither term changes a spin on the
assigned interval of the other. When a term remains, the two choices
of product order in the tree reproduce exactly its two contributions.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Matrix
open scoped Classical

variable {b : Grid} {I : Span} {d : Data b} {F : Corrections b}
  {W T K Q : ℝ} {ω : Sample} {X Y : Tree b} {S U : Pool b}

namespace Tree

lemma scalar_unchanged (hd : Prepared d W T K Q) (hv : X.Valid)
    {δ : Config b.volume} (ha : ∀ i ∈ active b δ, i ∉ X.span.cells)
    (s : Config b.volume) : X.scalar d F ω (xor s δ) = X.scalar d F ω s := by
  apply hv.reads hd F ω
  intro i hi
  have hz : δ i = false := by
    cases he : δ i with
    | false => rfl
    | true =>
      exact (ha _ (mem_active.mpr ⟨i,he,rfl⟩) (Span.mem_cells.mpr (Span.mem_sites.mp hi).2)).elim
  simp [xor,hz]

lemma bracket_zero (hd : Prepared d W T K Q) (hx : X.Valid) (hy : Y.Valid)
    (hc : ¬X.Contact Y) : bracket (X.op d F ω) (Y.op d F ω) = 0 := by
  have h₁ : ∀ i ∈ active b X.shift, i ∉ Y.span.cells :=
    fun i hi hj => hc (.inl ⟨i,hi,hj⟩)
  have h₂ : ∀ i ∈ active b Y.shift, i ∉ X.span.cells :=
    fun i hi hj => hc (.inr ⟨i,hi,hj⟩)
  rw [bracket,sub_eq_zero]
  ext s t
  rw [op_mul,op_mul,op_apply,op_apply,xor_assoc,xor_assoc,xor_comm Y.shift,
    scalar_unchanged hd hx h₂,scalar_unchanged hd hy h₁]
  split <;> simp [mul_comm]

lemma comm_op_true (X Y : Tree b) :
    (comm X Y true).op d F ω = X.factor Y • (X.op d F ω * Y.op d F ω) := by
  ext s t
  rw [op_apply,Matrix.smul_apply,op_mul,op_apply,xor_assoc,shift,Complex.real_smul]
  split <;> simp [scalar,endpoint,sign,mul_assoc]

lemma comm_op_false (X Y : Tree b) :
    (comm X Y false).op d F ω = -(X.factor Y • (Y.op d F ω * X.op d F ω)) := by
  ext s t
  rw [op_apply,Matrix.neg_apply,Matrix.smul_apply,op_mul,op_apply,xor_assoc,
    xor_comm Y.shift,shift,Complex.real_smul]
  split <;> simp [scalar,endpoint,sign]
  ring

lemma comm_weighted (X Y : Tree b) (f : Span → ℝ) :
    f (comm X Y true).span • (comm X Y true).op d F ω +
      f (comm X Y false).span • (comm X Y false).op d F ω =
    X.factor Y • (f (X.span.join Y.span) • bracket (X.op d F ω) (Y.op d F ω)) := by
  rw [comm_op_true,comm_op_false,span,span,smul_neg,← sub_eq_add_neg,
    ← smul_sub,← smul_sub,smul_comm,bracket]

end Tree

namespace Pool

def attach (S U : Pool b) : Pool b :=
  (((S ×ˢ U).filter fun p => p.1.Contact p.2) ×ˢ univ).image
    fun z => Tree.comm z.1.1 z.1.2 z.2

@[simp] lemma mem_attach :
    X ∈ attach S U ↔ ∃ Y ∈ S, ∃ Z ∈ U, Y.Contact Z ∧ ∃ o, Tree.comm Y Z o = X := by
  rw [attach]
  constructor
  · intro h
    obtain ⟨⟨⟨Y,Z⟩,o⟩,hh,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hc⟩ := mem_filter.mp (mem_product.mp hh).1
    exact ⟨Y,(mem_product.mp hm).1,Z,(mem_product.mp hm).2,hc,o,rfl⟩
  rintro ⟨Y,hy,Z,hz,hc,o,rfl⟩
  exact mem_image.mpr ⟨((Y,Z),o),mem_product.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hy,hz⟩,hc⟩,mem_univ _⟩,rfl⟩

lemma attach_weighted (hd : Prepared d W T K Q) (hS : ∀ X ∈ S, X.Valid)
    (hU : ∀ Y ∈ U, Y.Valid) {c : ℝ} (hc : ∀ X ∈ S, ∀ Y ∈ U, X.factor Y = c)
    (f : Span → ℝ) :
    (attach S U).weighted d F ω f =
      c • ∑ X ∈ S, ∑ Y ∈ U, f (X.span.join Y.span) • bracket (X.op d F ω) (Y.op d F ω) := by
  rw [weighted,attach,sum_image]
  · rw [sum_product,sum_filter,sum_product,smul_sum]
    refine sum_congr rfl fun X hx => ?_
    rw [smul_sum]
    refine sum_congr rfl fun Y hy => ?_
    split
    next =>
      rw [Fintype.sum_bool,Tree.comm_weighted,hc X hx Y hy]
    next h =>
      rw [Tree.bracket_zero hd (hS X hx) (hU Y hy) h,smul_zero,smul_zero]
  · rintro ⟨⟨X,Y⟩,o⟩ _ ⟨⟨Z,V⟩,p⟩ _ he
    simpa [and_assoc] using he

lemma attach_op (hd : Prepared d W T K Q) (hS : ∀ X ∈ S, X.Valid)
    (hU : ∀ Y ∈ U, Y.Valid) {c : ℝ} (hc : ∀ X ∈ S, ∀ Y ∈ U, X.factor Y = c) :
    (attach S U).op d F ω = c • bracket (S.op d F ω) (U.op d F ω) := by
  rw [← weighted_one,attach_weighted hd hS hU hc]
  simp only [one_smul,bracket,op,sum_mul,mul_sum,sum_sub_distrib]
  rw [sum_comm (s := S) (t := U) (f := fun X Y => Y.op d F ω * X.op d F ω),
    sum_comm (s := S) (t := U) (f := fun X Y => X.op d F ω * Y.op d F ω)]

private lemma right_star (he : U.Hermitian d F ω) (B : Op b.volume) (f : Span → ℝ) :
    ∑ Y ∈ U, f Y.span • bracket B (star (Y.op d F ω)) =
      ∑ Y ∈ U, f Y.span • bracket B (Y.op d F ω) := by
  calc
    _ = bracket B (star (U.weighted d F ω f)) := by
      simp only [bracket,weighted,star_sum,star_smul,star_trivial,mul_sum,sum_mul,
        mul_smul_comm,smul_mul_assoc,smul_sub,sum_sub_distrib]
    _ = _ := by
      rw [he f]
      simp only [bracket,weighted,mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,smul_sub,
        sum_sub_distrib]

private lemma left_star (he : S.Skew d F ω) (B : Op b.volume) (f : Span → ℝ) :
    ∑ X ∈ S, f X.span • bracket (star (X.op d F ω)) B =
      -(∑ X ∈ S, f X.span • bracket (X.op d F ω) B) := by
  calc
    _ = bracket (star (S.weighted d F ω f)) B := by
      simp only [bracket,weighted,star_sum,star_smul,star_trivial,mul_sum,sum_mul,
        mul_smul_comm,smul_mul_assoc,smul_sub,sum_sub_distrib]
    _ = _ := by
      rw [he f]
      simp only [bracket,weighted,neg_mul,mul_neg,mul_sum,sum_mul,mul_smul_comm,
        smul_mul_assoc,smul_sub,sum_sub_distrib,neg_sub_neg,neg_sub]

lemma attach_hermitian (hd : Prepared d W T K Q) (hS : ∀ X ∈ S, X.Valid)
    (hU : ∀ Y ∈ U, Y.Valid) {c : ℝ} (hc : ∀ X ∈ S, ∀ Y ∈ U, X.factor Y = c)
    (hs : S.Skew d F ω) (hu : U.Hermitian d F ω) :
    (attach S U).Hermitian d F ω := by
  intro f
  rw [attach_weighted hd hS hU hc,star_smul,star_trivial]
  have hb (X Y : Tree b) : star (bracket (X.op d F ω) (Y.op d F ω)) =
      -bracket (star (X.op d F ω)) (star (Y.op d F ω)) := by
    rw [bracket,bracket,star_sub,star_mul,star_mul,neg_sub]
  have hy (X : Tree b) :=
    right_star hu (star (X.op d F ω)) (fun J => f (X.span.join J))
  have hx (Y : Tree b) := left_star hs (Y.op d F ω) (fun J => f (J.join Y.span))
  simp only [star_sum,star_smul,star_trivial,hb,smul_neg,sum_neg_distrib,hy]
  rw [sum_comm,sum_comm (s := S) (t := U)]
  simp only [hx,sum_neg_distrib,smul_neg,neg_neg]

end Pool

end Mbl.Heisenberg.Rotation
