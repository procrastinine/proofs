module

public import Mbl.Heisenberg.Rotation.Pool
public import Mbl.Heisenberg.Rotation.Denominators

/-!
# Transferring the diagonal terms at the end of a scale

After all intervals of one length have been rotated, the remaining
terms of that length have zero shift. The diagonal is obtained by
taking the real part in the definition of the correction. This takes
the original value on the event where each assigned sum is Hermitian.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Matrix Mbl.Memory
open scoped Classical

variable {b : Grid} {I : Span} {d : Data b} {F : Corrections b}
  {ω : Sample} {a z V : Pool b} {X : Tree b} {r : ℕ}

/-- The set of all intervals at a given scale. -/
def Span.atLength (b : Grid) (r : ℕ) := (Span.all b).filter fun I => I.len = r

@[simp] lemma Span.mem_atLength :
    I ∈ Span.atLength b r ↔ I.Valid b ∧ I.len = r := by
  simp only [Span.atLength,mem_filter,Span.mem_all]

lemma level_one (d : Data b) (F : Corrections b) (ω : Sample) :
    levelOp d F ω 1 = realDiag (d.diagonal ω) := by
  have he : Span.shorter b b.full 1 = ∅ := by
    ext J
    simp only [Span.mem_shorter,notMem_empty,iff_false]
    exact fun h => h.2.1.not_ge h.1.len_pos
  apply congrArg realDiag
  funext s
  simp [level,he]

lemma level_succ (d : Data b) (F : Corrections b) (ω : Sample) (r : ℕ) :
    levelOp d F ω (r+1) = levelOp d F ω r + ∑ J ∈ Span.atLength b r, realDiag (F J ω) := by
  have he : Span.shorter b b.full (r+1) =
      Span.shorter b b.full r ∪ Span.atLength b r := by
    ext J
    by_cases hj : J.Valid b
    · simp only [Span.mem_shorter,mem_union,Span.mem_atLength,hj,Grid.in_full hj,
        true_and,and_true]
      omega
    · simp [hj]
  have hd : Disjoint (Span.shorter b b.full r) (Span.atLength b r) :=
    disjoint_left.mpr fun _ h h' => (Span.mem_shorter.mp h).2.1.ne (Span.mem_atLength.mp h').2
  ext s t
  rw [Matrix.add_apply,Matrix.sum_apply]
  by_cases hst : s = t
  · subst t
    simp only [levelOp,level,he,sum_union hd,realDiag,diagonal_apply_eq,
      Complex.ofReal_add,Complex.ofReal_sum,add_assoc]
  · simp [levelOp,realDiag,hst]

namespace Pool

def frozen (V : Pool b) (r : ℕ) : Pool b := V.filter fun X => X.span.len = r

def rest (V : Pool b) (r : ℕ) : Pool b := V.filter fun X => X.span.len ≠ r

@[simp] lemma mem_frozen : X ∈ V.frozen r ↔ X ∈ V ∧ X.span.len = r := mem_filter
@[simp] lemma mem_rest : X ∈ V.rest r ↔ X ∈ V ∧ X.span.len ≠ r := mem_filter

lemma op_frozen_rest (V : Pool b) (r : ℕ) :
    V.op d F ω = (V.frozen r).op d F ω + (V.rest r).op d F ω :=
  (sum_filter_add_sum_filter_not V (fun X => X.span.len = r) _).symm

lemma Hermitian.frozen (h : V.Hermitian d F ω) (r : ℕ) :
    (V.frozen r).Hermitian d F ω := h.filter (fun I => I.len = r)

lemma Hermitian.rest (h : V.Hermitian d F ω) (r : ℕ) :
    (V.rest r).Hermitian d F ω := h.filter (fun I => I.len ≠ r)

lemma Auxiliary.diagonal_op (ha : a.Auxiliary) (hv : I.Valid b)
    (he : IsSelfAdjoint ((a.part I).op d (a.corrections d) ω)) :
    (a.part I).op d (a.corrections d) ω = realDiag (a.corrections d I ω) := by
  ext s t
  by_cases hst : s = t
  · subst t
    have hr : star ((a.part I).op d (a.corrections d) ω s s) =
        (a.part I).op d (a.corrections d) ω s s := by
      rw [← Matrix.star_apply,show star _ = _ from he]
    rw [realDiag,Matrix.diagonal_apply_eq,← Complex.conj_eq_iff_re.mp hr]
    congr 1
    rw [ha.formula d hv,op,Matrix.sum_apply,Complex.re_sum]
    exact sum_congr rfl fun X hx => by
      simp only [Tree.op_apply,ha.diagonal X (mem_part.mp hx).1,xor_zero,ite_true]
  · rw [realDiag,Matrix.diagonal_apply_ne _ hst,op,Matrix.sum_apply]
    exact sum_eq_zero fun X hx => by
      simp only [Tree.op_apply,ha.diagonal X (mem_part.mp hx).1,xor_zero,ite_eq_right hst]

/-- All diagonal terms strictly below r have their final values. -/
def Agrees (a z : Pool b) (r : ℕ) : Prop :=
  ∀ X : Tree b, X.span.len < r → (X ∈ a ↔ X ∈ z)

lemma Agrees.previous (h : Agrees (a ∪ V.frozen r) z (r+1)) : Agrees a z r := by
  intro X hx
  simpa only [mem_union,mem_frozen,hx.ne,and_false,or_false] using
    h X (hx.trans (Nat.lt_succ_self r))

lemma Agrees.at_scale (h : Agrees (a ∪ V.frozen r) z (r+1))
    (ha : ∀ X ∈ a, X.span.len < r) (hi : I.len = r) :
    (V.frozen r).part I = z.part I := by
  ext X
  by_cases hx : X.span = I
  · have hh : X.span.len = r := hx ▸ hi
    have hn : X ∉ a := fun hX => (ha X hX).ne hh
    simpa only [mem_part,hx,and_true,mem_union,hn,false_or] using
      h X (by omega)
  simp [hx]

theorem frozen_transfer (h : Agrees (a ∪ V.frozen r) z (r+1))
    (ha : ∀ X ∈ a, X.span.len < r) (hz : z.Auxiliary) (hv : ∀ X ∈ V, X.Valid)
    (he : V.Hermitian d (z.corrections d) ω) :
    levelOp d (z.corrections d) ω (r+1) + (V.rest r).op d (z.corrections d) ω =
      levelOp d (z.corrections d) ω r + V.op d (z.corrections d) ω := by
  have hL (X : Tree b) (hX : X ∈ V.frozen r) : X.span ∈ Span.atLength b r :=
    Span.mem_atLength.mpr ⟨(hv _ (mem_frozen.mp hX).1).span,(mem_frozen.mp hX).2⟩
  rw [level_succ,op_frozen_rest V r,op_partition _ hL,← add_assoc]
  congr 2
  refine sum_congr rfl fun I hi => ?_
  obtain ⟨hv,hl⟩ := Span.mem_atLength.mp hi
  have hh := ((he.frozen r).part I).op
  rw [h.at_scale ha hl] at hh ⊢
  exact (hz.diagonal_op hv hh).symm

end Pool

end Mbl.Heisenberg.Rotation
