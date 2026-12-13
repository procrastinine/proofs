module

public import Mbl.Heisenberg.Rotation.Bands
public import Mbl.Heisenberg.Rotation.Cancellation

/-!
# Propagation of a boundary observable

When a rotation crosses a band boundary, the error depends only on
the part of the observable outside a slightly shorter band. This gives
a multiplicative cost depending on the length of the rotating interval,
whose sum over all possible intervals is at most the length of the grid.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Real Mbl.Memory
open scoped Matrix.Norms.L2Operator Classical

variable {b : Grid} {M : Finset Span} {I : Span} {K : ℝ} {e : Bool}
  {Λ : Finset ℤ} {A B U : Op Λ}

lemma coords_fixed (hu : U ∈ unitary (Op Λ)) (hc : Commute U A) : coords U A = A := by
  rw [coords,mul_assoc,← hc.eq,← mul_assoc,(Unitary.mem_iff.mp hu).1,one_mul]

lemma coords_change (hu : U ∈ unitary (Op Λ)) (hc : Commute U B) (A : Op Λ) :
    ‖coords U A - A‖ ≤ 2*‖U-1‖*‖A-B‖ := by
  have h : U * (coords U A - A) = bracket (1-U) (A-B) := by
    rw [mul_sub,coords,← mul_assoc,← mul_assoc,(Unitary.mem_iff.mp hu).2,one_mul]
    simp only [bracket,sub_mul,mul_sub,one_mul,mul_one,hc.eq]
    abel
  rw [← CStarRing.norm_mem_unitary_mul _ hu,h,norm_sub_rev U]
  exact bracket_norm _ _

def tailBound (M : Finset Span) (K : ℝ) (j : ℤ) :=
  exp (mass M - 100*K*((j:ℝ)-R))

def Tail (b : Grid) (M : Finset Span) (K : ℝ) (e : Bool) (A : Op Λ) : Prop :=
  ∀ j : ℤ, ∃ B : Op Λ, Supported (b.band e j) B ∧ ‖A-B‖ ≤ tailBound M K j

lemma Tail.initial (hK : 1 ≤ K) (ha : ‖A‖ ≤ 1) (hs : Supported (b.band e R) A) :
    Tail b ∅ K e A := by
  intro j
  rcases le_total (R:ℤ) j with h|h
  · exact ⟨A,hs.mono (b.band_mono e h),by rw [sub_self,norm_zero]; exact (exp_pos _).le⟩
  refine ⟨0,Supported.zero _,?_⟩
  rw [sub_zero]
  apply ha.trans
  apply one_le_exp_iff.mpr
  have hj : (j:ℝ) ≤ R := by exact_mod_cast h
  simp only [mass,sum_empty,zero_sub]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hj))

lemma tailBound_mono (hn : I ∉ M) (K : ℝ) (j : ℤ) :
    tailBound M K j ≤ tailBound (insert I M) K j := by
  unfold tailBound
  rw [mass_insert hn,exp_le_exp]
  linarith [exp_pos (-(I.len:ℝ))]

lemma tailBound_step (hn : I ∉ M) (hi : I.Valid b) (hK : 1 ≤ K)
    {j k : ℤ} (hjk : j-k ≤ (I.outer b).len) :
    2*exp (-49000*K*I.len)*tailBound M K k + tailBound M K j ≤ tailBound (insert I M) K j := by
  have hj : (j:ℝ)-k ≤ 83*I.len := by
    have h' : j-k ≤ (83:ℤ)*I.len := hjk.trans (by exact_mod_cast hi.outer_size)
    exact_mod_cast h'
  have hl : (1:ℝ) ≤ I.len := by exact_mod_cast hi.len_pos
  have h₁ : 2 ≤ exp (I.len:ℝ) := by linarith [add_one_le_exp (I.len:ℝ)]
  have h₂ : 2*exp (-49000*K*I.len)*tailBound M K k ≤ exp (-(I.len:ℝ))*tailBound M K j := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le) (exp_pos _).le).trans ?_
    unfold tailBound
    rw [←exp_add,←exp_add,←exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ K by linarith),
      mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) I.len)]
  refine (add_le_add_left h₂ (tailBound M K j)).trans ?_
  rw [← add_one_mul,tailBound,tailBound,mass_insert hn,add_sub_assoc,exp_add]
  exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le

theorem Tail.turn (h : Tail b M K e A) (hn : I ∉ M) (hi : I.Valid b) (hK : 1 ≤ K)
    (hu : U ∈ unitary (Op Λ)) (hs : Supported ((I.outer b).sites b) U)
    (hc : ‖U-1‖ ≤ exp (-49000*K*I.len)) : Tail b (insert I M) K e (coords U A) := by
  intro j
  obtain ⟨B,hb,he⟩ := h j
  rcases b.band_or_disjoint (I.outer b) e j with hsub|⟨k,hjk,hd⟩
  · have hU := hs.mono hsub
    refine ⟨coords U B,(hU.star.mul hb).mul hU,?_⟩
    rw [←coords_sub,coords_norm hu]
    exact he.trans (tailBound_mono hn K j)
  obtain ⟨C,hc',he'⟩ := h k
  refine ⟨B,hb,(norm_sub_le_norm_sub_add_norm_sub _ A _).trans ?_⟩
  refine (add_le_add ((coords_change hu (hs.commute hc' hd) A).trans ?_) he).trans
    (tailBound_step hn hi hK hjk)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) he' (norm_nonneg _)
    (by positivity)

theorem Tail.middle (h : Tail b M K e A) (hM : M ⊆ Span.all b) (hK : 1 ≤ K)
    (hn : 4*R+2 ≤ b.n) :
    ∃ B : Op Λ, Supported (b.band e (b.n/2)) B ∧ ‖A-B‖ ≤ exp (-20*K*b.n) := by
  obtain ⟨B,hb,he⟩ := h (b.n/2)
  refine ⟨B,hb,he.trans (exp_le_exp.mpr ?_)⟩
  have hl : (b.n:ℤ) ≤ 4*((b.n:ℤ)/2-R) := by omega
  have hl' : (b.n:ℝ) ≤ 4*((((b.n:ℤ)/2):ℤ):ℝ)-4*R := by
    rw [←mul_sub]
    exact_mod_cast hl
  linarith [mul_le_mul_of_nonneg_left hl' (show 0 ≤ K by linarith),
    mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) b.n),
    mass_le hM,Nat.cast_nonneg (α := ℝ) b.n]

end Mbl.Heisenberg.Rotation

