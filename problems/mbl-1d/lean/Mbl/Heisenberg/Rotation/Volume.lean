module

public import Mbl.Heisenberg.Rotation.Pool

/-!
# Bounds on collections of assigned intervals

Generators belonging to a single rotation have assigned intervals
between the two collars of the principal input. Summing over all these
intervals leaves exponential decay in the size of that input.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Real
open scoped Matrix.Norms.L2Operator

variable {b : Grid} {I J : Span} {d : Data b} {F : Corrections b}
  {q : ℕ} {C : Certificate b q} {W T K Q : ℝ} {ω : Sample} {S : Pool b}

lemma Span.Valid.outer_size (h : I.Valid b) : (I.outer b).len ≤ 83*I.len := by
  have hp := h.len_pos
  have h' : (I.outer b).len ≤ 3*I.len+4*R := by
    simp only [outer,Span.expand,len]
    omega
  norm_num [R] at h'
  omega

lemma Span.Valid.full (h : I.Valid b) (hl : b.n ≤ I.len) : I = b.full := by
  unfold Span.Valid at h
  unfold Span.len at hl
  ext <;> simp only [Grid.full] <;> omega

namespace Pool

lemma op_norm_in (hd : Prepared d W T K Q) (hs : Small q b T K Q)
    (hx : Success C.toFamily d F K b.full ω) (hv : ∀ X ∈ S, X.Valid)
    (hw : ∀ X ∈ S, X.span.Within I) (m : ℕ) (hm : ∀ X ∈ S, m ≤ X.span.len) :
    ‖S.op d F ω‖ ≤ (I.len:ℝ)^2 * exp (-50000*K*m) := by
  let L := (Span.shorter b I (b.n+1)).filter fun J => m ≤ J.len
  have hl (X : Tree b) (hX : X ∈ S) : X.span ∈ L := mem_filter.mpr
    ⟨Span.mem_shorter.mpr ⟨(hv X hX).span,Nat.lt_succ_of_le (hv X hX).span.len_le,
      hw X hX⟩,hm X hX⟩
  rw [S.op_partition hl]
  refine (norm_sum_le _ _).trans ?_
  have hstep (J : Span) (hj : J ∈ L) : ‖(S.part J).op d F ω‖ ≤ exp (-50000*K*m) := by
    have hJ : m ≤ J.len := (mem_filter.mp hj).2
    refine (op_norm hd hs hx (fun X hX => hv X (mem_part.mp hX).1)
      (fun _ hX => (mem_part.mp hX).2)).trans ?_
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast hJ)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs.positive.le))
  refine (sum_le_sum hstep).trans ?_
  rw [sum_const,nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right (by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans (Span.shorter_card b I (b.n+1)))
    (exp_pos _).le

lemma total_norm (hd : Prepared d W T K Q) (hs : Small q b T K Q)
    (hx : Success C.toFamily d F K b.full ω) (hv : ∀ X ∈ S, X.Valid) :
    ‖S.op d F ω‖ ≤ (b.n:ℝ)^2 := by
  simpa using op_norm_in hd hs hx hv (fun X hX => Grid.in_full (hv X hX).span)
    0 (fun _ _ => Nat.zero_le _)

lemma end_norm (hd : Prepared d W T K Q) (hs : Small q b T K Q)
    (hx : Success C.toFamily d F K b.full ω) (hv : ∀ X ∈ S, X.Valid)
    (hm : ∀ X ∈ S, b.n ≤ X.span.len) :
    ‖S.op d F ω‖ ≤ exp (-50000*K*b.n) := by
  simpa only [decay,Grid.full_len] using op_norm hd hs hx hv
    (fun X hX => (hv X hX).span.full (hm X hX))

lemma generator_norm (hd : Prepared d W T K Q) (hs : Small q b T K Q)
    (hx : Success C.toFamily d F K b.full ω) (hv : ∀ X ∈ S, X.Valid) (hI : I.Valid b)
    (hw : ∀ X ∈ S, X.span.Within (I.outer b)) (hm : ∀ X ∈ S, I.len ≤ X.span.len) :
    ‖S.op d F ω‖ ≤ exp (-49000*K*I.len) := by
  refine (op_norm_in hd hs hx hv hw I.len hm).trans ?_
  have h₁ : ((I.outer b).len:ℝ) ≤ exp (83*I.len) := by
    have h₂ : ((I.outer b).len:ℝ) ≤ 83*I.len := by exact_mod_cast hI.outer_size
    linarith [Real.add_one_le_exp (83*I.len)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2)
    (exp_pos _).le).trans ?_
  rw [sq,← exp_add,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hs.one (Nat.cast_nonneg (α := ℝ) I.len),
    Nat.cast_nonneg (α := ℝ) I.len]

end Pool

end Mbl.Heisenberg.Rotation
