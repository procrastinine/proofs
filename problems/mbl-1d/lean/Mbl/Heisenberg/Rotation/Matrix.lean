module

public import Mbl.Heisenberg.Rotation.Fixed

/-!
# From scalar terms to operators

A tree has one permitted column in each row, specified by its shift.
The Euclidean operator norm is therefore controlled by an entrywise
bound with no dimension factor. The support and total-charge rules
are also inherited from the scalar expansion.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Mbl.Memory Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {Λ : Finset ℤ} {b : Grid} {I : Span} {d : Data b} {F : Corrections b}
  {q : ℕ} {C : Certificate b q} {W T K Q : ℝ} {ω : Sample} {X Y : Tree b}

lemma xor_eq_iff (s t δ : Config Λ) : xor s δ = t ↔ δ = xor s t :=
  ⟨fun h => by rw [← h,xor_cancel_left],fun h => by rw [h,xor_cancel_left]⟩

lemma xor_swap (s t δ : Config Λ) : xor s δ = t ↔ xor t δ = s :=
  ⟨fun h => by rw [← h,xor_cancel_right],fun h => by rw [← h,xor_cancel_right]⟩

@[simp] lemma xor_self (s : Config Λ) : xor s s = fun _ => false := by
  funext i
  simp [xor]

lemma active_empty_iff (δ : Config b.volume) :
    ¬(active b δ).Nonempty ↔ δ = fun _ => false := by
  constructor
  · intro hn
    funext i
    cases he : δ i with
    | false => rfl
    | true => exact (hn ⟨_,mem_active.mpr ⟨i,he,rfl⟩⟩).elim
  rintro rfl ⟨_,h⟩
  obtain ⟨i,hi,_⟩ := mem_active.mp h
  exact Bool.false_ne_true hi

lemma unchanged {δ : Config b.volume} (hs : active b δ ⊆ I.cells)
    {i : ↥b.volume} (hi : i.val ∉ I.sites b) : δ i = false := by
  cases he : δ i with
  | false => rfl
  | true =>
    have hh := hs (mem_active.mpr ⟨i,he,rfl⟩)
    exact (hi (Span.mem_sites.mpr ⟨i.property,Span.mem_cells.mp hh⟩)).elim

namespace Tree

def op (d : Data b) (F : Corrections b) (ω : Sample) (X : Tree b) : Op b.volume :=
  Matrix.of fun s t => if xor s X.shift = t then X.scalar d F ω s else 0

lemma op_apply (d : Data b) (F : Corrections b) (ω : Sample) (X : Tree b)
    (s t : Config b.volume) : X.op d F ω s t =
      if xor s X.shift = t then X.scalar d F ω s else 0 := rfl

lemma op_mul (d : Data b) (F : Corrections b) (ω : Sample) (X : Tree b)
    (A : Op b.volume) (s t : Config b.volume) :
    (X.op d F ω * A) s t = X.scalar d F ω s * A (xor s X.shift) t := by
  rw [Matrix.mul_apply]
  simp [op_apply,ite_mul]

lemma op_norm_of_entries {M : ℝ} (hm : 0 ≤ M)
    (he : ∀ s, ‖X.scalar d F ω s‖ ≤ M) : ‖X.op d F ω‖ ≤ M := by
  let v (s : Config b.volume) := X.scalar d F ω s * star (X.scalar d F ω s)
  have hh : X.op d F ω * star (X.op d F ω) = Matrix.diagonal v := by
    ext s t
    rw [op_mul,Matrix.star_apply,op_apply,Matrix.diagonal_apply]
    have hi : xor t X.shift = xor s X.shift ↔ s = t := by
      rw [xor_swap,xor_cancel_right]
    by_cases hst : s = t
    · subst t
      simp [v]
    simp [hi,hst]
  have hb : ‖X.op d F ω‖ * ‖X.op d F ω‖ ≤ M*M := by
    rw [← CStarRing.norm_self_mul_star,hh,Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hm hm)).mpr fun s => ?_
    unfold v
    rw [norm_mul,norm_star]
    exact mul_le_mul (he s) (he s) (norm_nonneg _) hm
  nlinarith

lemma Valid.op_norm (hv : X.Valid) (hd : Prepared d W T K Q) (hs : Small q b T K Q)
    (hx : Success C.toFamily d F K I ω) (hw : X.span.Within I) :
    ‖X.op d F ω‖ ≤ Real.exp (rate q b K X.span X.weight) :=
  op_norm_of_entries (Real.exp_pos _).le (hv.scalar_norm hd hs hx hw)

lemma Valid.op_supported (hv : X.Valid) (hd : Prepared d W T K Q) (F : Corrections b) (ω : Sample) :
    Supported (X.span.sites b) (X.op d F ω) := by
  constructor
  · intro s t hn i hi
    have ht : xor s X.shift = t := by
      by_contra h
      exact hn (by simp [op_apply,h])
    have hz := unchanged hv.supported (i := i) (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
    rw [← ht]
    simp [xor,hz]
  · intro g hg s t
    have hr : xor (ProductSystem.relabel g s) X.shift = ProductSystem.relabel g (xor s X.shift) := by
      funext i
      by_cases hi : i.val ∈ X.span.sites b
      · simp only [xor,ProductSystem.relabel,hg i (mem_filter.mpr ⟨mem_univ _,hi⟩)]
      simp [xor,ProductSystem.relabel,unchanged hv.supported hi]
    have he : ProductSystem.relabel g (xor s X.shift) = ProductSystem.relabel g t ↔
        xor s X.shift = t := (Equiv.piCongrRight g).injective.eq_iff
    have hh := hv.reads hd F ω (ProductSystem.relabel g s) s
      (fun i hi => hg i (mem_filter.mpr ⟨mem_univ _,hi⟩) _)
    simp only [op_apply,hr,hh,he]

lemma Valid.charge (hv : X.Valid) (hd : Prepared d W T K Q) (s : Config b.volume)
    (hn : X.scalar d F ω s ≠ 0) :
    count b.volume b.right s = count b.volume b.right (xor s X.shift) := by
  induction hv generalizing s with
  | @leaf k δ hk _ =>
    have h := congrArg (fun A : Op b.volume => A s (xor s δ)) (hd.P_commute k hk ω).eq
    simp only [Grid.total,left,realDiag,Matrix.mul_diagonal,Matrix.diagonal_mul] at h
    rw [mul_comm] at h
    exact Complex.ofReal_injective (mul_right_cancel₀ hn h.symm)
  | @comm X Y o _ _ _ _ _ _ _ hx hy =>
    rw [scalar,mul_ne_zero_iff,mul_ne_zero_iff] at hn
    have h₁ := hx _ hn.1.2
    have h₂ := hy _ hn.2
    rw [shift]
    cases o
    · rw [xor_comm X.shift Y.shift,← xor_assoc]
      exact h₂.trans h₁
    · rw [← xor_assoc]
      exact h₁.trans h₂
  | inv0 _ _ _ hx =>
    rw [scalar,mul_ne_zero_iff] at hn
    exact hx s hn.2
  | inv1 _ _ _ _ _ hx _ =>
    rw [scalar,mul_ne_zero_iff,mul_ne_zero_iff] at hn
    exact hx s hn.1.2
  | inv2 _ _ _ _ _ _ _ hx _ _ =>
    rw [scalar,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at hn
    exact hx s hn.1.1.2

lemma Valid.op_commute (hv : X.Valid) (hd : Prepared d W T K Q) (F : Corrections b) (ω : Sample) :
    Commute (X.op d F ω) b.total := by
  rw [Commute,SemiconjBy,Grid.total,left,realDiag]
  ext s t
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,op_apply]
  split
  next he =>
    subst t
    by_cases hn : X.scalar d F ω s = 0
    · simp [hn]
    rw [hv.charge hd s hn,mul_comm]
  next => simp

end Tree

namespace Pool

/-- Matrix reconstructed from a finite collection of expansion terms. -/
def op (d : Data b) (F : Corrections b) (ω : Sample) (S : Pool b) :=
  ∑ X ∈ S, X.op d F ω

lemma op_commute (hd : Prepared d W T K Q) (F : Corrections b) (ω : Sample)
    {S : Pool b} (hv : ∀ X ∈ S, X.Valid) : Commute (S.op d F ω) b.total :=
  Commute.sum_left _ _ _ (fun X hX => (hv X hX).op_commute hd F ω)

lemma op_supported (hd : Prepared d W T K Q) (F : Corrections b) (ω : Sample)
    {S : Pool b} (hv : ∀ X ∈ S, X.Valid) (hs : ∀ X ∈ S, X.span.Within I) :
    Supported (I.sites b) (S.op d F ω) := Supported.sum _ fun X hX =>
  ((hv X hX).op_supported hd F ω).mono ((hs X hX).sites_subset b)

lemma op_norm (hd : Prepared d W T K Q) (hs : Small q b T K Q)
    (hx : Success C.toFamily d F K b.full ω)
    {S : Pool b} (hv : ∀ X ∈ S, X.Valid) (hw : ∀ X ∈ S, X.span = I) :
    ‖S.op d F ω‖ ≤ decay K I := by
  refine (norm_sum_le _ _).trans ?_
  have he := C.sum_bound S hv hw K (fun X => ‖X.op d F ω‖) zero_le_one
    (fun X hX => by simpa only [mul_one] using
      (hv X hX).op_norm hd hs hx (Grid.in_full (hv X hX).span))
  rwa [mul_one] at he

end Pool

end Mbl.Heisenberg.Rotation
