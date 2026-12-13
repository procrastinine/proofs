module

public import Mbl.Heisenberg.Rotation.Bands
public import Mbl.Heisenberg.Rotation.Taylor
public import Mbl.Heisenberg.Current

/-!
# Splitting a corrected current into three commutators

Across the left contact the relevant interval operator is the correction
minus the total charge. At the right contact only the correction matters.
This leaves the commutator on the isolated interval as the third term.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Real Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {Λ Γ : Finset ℤ}

lemma bracket_add_left (A B C : Op Λ) : bracket (A+B) C = bracket A C + bracket B C := by
  unfold bracket
  noncomm_ring

lemma bracket_sub_left (A B C : Op Λ) : bracket (A-B) C = bracket A C - bracket B C := by
  unfold bracket
  noncomm_ring

lemma bracket_sub (A B C : Op Λ) : bracket A (B-C) = bracket A B - bracket A C := by
  unfold bracket
  noncomm_ring

lemma bracket_coords {U : Op Λ} (hu : U ∈ unitary (Op Λ)) (A B : Op Λ) :
    coords U (bracket A B) = bracket (coords U A) (coords U B) := by
  rw [bracket,coords_sub,coords_mul hu,coords_mul hu,bracket]

lemma bracket_embed (h : Λ ⊆ Γ) (A B : Op Λ) :
    embed h (bracket A B) = bracket (embed h A) (embed h B) := by
  rw [bracket,map_sub,map_mul,map_mul,bracket]

lemma bracket_vanish {A B : Op Λ} (h : Commute A B) : bracket A B = 0 := sub_eq_zero.mpr h.eq

namespace Grid

variable (b : Grid)

def middle := b.x+b.B*((b.n:ℤ)/2)

def halfCharge := left b.volume b.middle

lemma length_pos : 1 ≤ b.length := Nat.mul_pos b.Bpos b.npos

lemma ends : b.x < b.right := by
  have := b.length_pos
  unfold right
  omega

lemma middle_pos : b.x ≤ b.middle :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (by omega))

lemma middle_right : b.middle ≤ b.right-b.B*((b.n:ℤ)/2) := by
  have h := mul_le_mul_of_nonneg_left (show (b.n:ℤ)/2 + (b.n:ℤ)/2 ≤ b.n by omega)
    (Int.natCast_nonneg b.B)
  rw [mul_add] at h
  simp only [middle,right,length,Nat.cast_mul]
  omega

lemma middle_le : b.middle ≤ b.right :=
  b.middle_right.trans (sub_le_self _ (mul_nonneg (by positivity) (by omega)))

lemma left_zero : left b.volume b.x = 0 := by
  have h : b.volume.filter (fun i => i ≤ b.x) = ∅ := by
    exact filter_eq_empty_iff.mpr fun i hi => (b.mem_volume.mp hi).1.not_ge
  rw [left_eq_sum,h,sum_empty]

lemma half_supported : Supported (Ioc b.x b.middle) b.halfCharge := by
  simpa only [b.left_zero,sub_zero,halfCharge] using left_sub_supported b.volume b.middle_pos

lemma other_supported : Supported (Ioc b.middle b.right) (b.halfCharge-b.total) := by
  have h := left_sub_supported b.volume b.middle_le
  simpa only [zero_sub,neg_sub,halfCharge,total] using (Supported.zero _).sub h

lemma half_norm : ‖b.halfCharge‖ ≤ b.length := by
  have h := left_sub_norm b.middle_pos b.volume
  rw [b.left_zero,sub_zero] at h
  have hm : (b.middle:ℝ) ≤ b.right := by exact_mod_cast b.middle_le
  refine h.trans ?_
  rw [right,Int.cast_add,Int.cast_natCast] at hm
  linarith

lemma other_norm : ‖b.halfCharge-b.total‖ ≤ b.length := by
  rw [norm_sub_rev]
  refine (left_sub_norm b.middle_le b.volume).trans ?_
  have hm : (b.x:ℝ) ≤ b.middle := by exact_mod_cast b.middle_pos
  rw [right,Int.cast_add,Int.cast_natCast]
  linarith

lemma embed_total (h : b.volume ⊆ Λ) : embed h b.total = left Λ b.right - left Λ b.x := by
  rw [total,←sub_zero (left b.volume b.right),←b.left_zero,left_sub_eq_sum b.ends.le,
    left_sub_eq_sum b.ends.le,map_sum]
  refine sum_congr rfl fun i hi => ?_
  change i ∈ b.volume at hi
  rw [number,ite_eq_left hi,map_smul,map_add,map_one,embed_Z h hi,number,ite_eq_left (h hi)]

lemma contact_eq (Λ : Finset ℤ) :
    contact b.volume Λ = exchange Λ b.x + exchange Λ b.right := by
  have hx := b.ends
  have hs : crossing b.volume Λ ⊆ {b.x,b.right} := by
    intro i hi
    simp only [mem_crossing,b.mem_volume,mem_insert,mem_singleton] at hi ⊢
    omega
  rw [contact,Finset.sum_subset hs,Finset.sum_pair hx.ne]
  intro i hi hn
  rw [exchange,dite_eq_right]
  simp only [mem_crossing,b.mem_volume,mem_insert,mem_singleton] at hi hn
  exact fun hp => hn ⟨hp.1,hp.2,by omega⟩

theorem current_split (h : b.volume ⊆ Λ) (A : Op b.volume) (W : ℝ) (ω : Sample) :
    bracket (H Λ W ω) (left Λ b.x + embed h A) =
      embed h (bracket (H b.volume W ω) A) +
        bracket (exchange Λ b.x) (embed h (A-b.total)) +
        bracket (exchange Λ b.right) (embed h A) := by
  have hleft : bracket (H Λ W ω) (left Λ b.x) = bracket (exchange Λ b.x) (left Λ b.x) :=
    commutator_left _ _ _ _
  have hout : Commute (embed sdiff_subset (H (Λ \ b.volume) W ω)) (embed h A) := by
    refine (embed_supported _ _).commute (embed_supported _ _) (disjoint_left.mpr ?_)
    intro i hi hi'
    exact (mem_sdiff.mp hi).2 hi'
  rw [bracket_add,hleft,Heisenberg.H_split h,contact_eq,bracket_add_left,bracket_add_left,
    bracket_vanish hout,bracket_add_left,bracket_embed,map_sub,b.embed_total,
    bracket_sub,bracket_sub,bracket_vanish (exchange_commute_left _ b.ends.ne)]
  abel

end Grid

end Mbl.Heisenberg.Rotation

