module

public import Quench.Thermal.Towers.Extension

/-!
# Frequencies of the two shifted families

A monomial shift cannot introduce a zero denominator. Positive
frequencies have no pole to cross, and the gamma sum controls their
tail. Negative frequencies use the absolute estimate for a shifted
pole.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

theorem NonPole.add_nat {a : ℝ} (ha : NonPole a) (n : ℕ) : NonPole (a+n) := by
  intro j
  rw [← add_assoc,add_right_comm,← Nat.cast_add]
  exact ha _

theorem NonPole.shift {a : ℝ} (h : a ∈ Ioo (-1) 1) (ha : a ≠ 0) (n : ℕ) :
    NonPole (a-n) := by
  intro i hi
  rcases lt_trichotomy i n with hl|he|hg
  · have hh : (i:ℝ)+1 ≤ n := by exact_mod_cast hl
    linarith [h.2]
  · subst i;apply ha;linarith
  have hh : (n:ℝ)+1 ≤ i := by exact_mod_cast hg
  linarith [h.1]

namespace Offsets

variable {o : Offsets} {a l v z : ℝ} {i : ℕ}

theorem Family.sum_ne (ha : o.Family a) (hl : o.Family l) : 1-a-l ≠ 0 := by
  rcases ha with rfl|rfl <;> rcases hl with rfl|rfl <;>
    linarith [o.positive,o.gap,o.upper]

theorem Family.nonPole (ha : o.Family a) (hz : o.Frequency i z) (m : ℕ) :
    NonPole (1-a+z+m) := by
  obtain ⟨l,hl,hu⟩ := hz
  refine NonPole.add_nat ?_ m
  rcases hu with rfl|rfl
  · exact nonPole_pos (by linarith [ha.lt,hl.pos,Nat.cast_nonneg (α := ℝ) i])
  rw [show 1-a+-((i:ℝ)+l) = (1-a-l)-i by ring]
  exact NonPole.shift ⟨by linarith [ha.lt,hl.lt],by linarith [ha.pos,hl.pos]⟩
    (ha.sum_ne hl) i

def majorant (o : Offsets) (a : ℝ) (m : ℕ) (z : ℝ) :=
  ∑' j, |betaTerm (1-o.B) (1-a+z+m) j|

theorem beta_range (o : Offsets) : 1-o.B ∈ Ioo 0 1 :=
  ⟨sub_pos.mpr o.B_mem.2,sub_lt_self _ o.B_mem.1⟩

private theorem majorant_pos (ha : o.Family a) (hl : o.Family l) (hv : v < o.B)
    (m : ℕ) : Bound (powWeight v) (fun i => o.majorant a m (i+l)) := by
  let t := 1-a+l+m
  have ht : 0 < t := by unfold t;linarith [ha.lt,hl.pos,Nat.cast_nonneg (α := ℝ) m]
  have hh := ((R_power ht (add_pos ht o.B_mem.1)).bound (power_J (-v)) (by linarith)).scale
    (Gamma (1-o.B) * Gamma o.B)
  have he : (fun i : ℕ => o.majorant a m (i+l)) =
      fun i => Gamma (1-o.B) * Gamma o.B * R t (t+o.B) i := by
    funext i
    have hi : 0 < (i:ℝ)+t := by positivity
    rw [majorant,show 1-a+((i:ℝ)+l)+m = i+t by unfold t;ring]
    have hg (j : ℕ) : |betaTerm (1-o.B) (i+t) j| = betaTerm (1-o.B) (i+t) j :=
      abs_of_pos (div_pos (R_pos o.beta_range.1 zero_lt_one j) (by positivity))
    simp_rw [hg]
    rw [← (betaSeries_hasSum o.beta_range (i+t)).tsum_eq.symm,
      betaSeries_eq o.beta_range (nonPole_pos hi),sub_sub_cancel,
      show (i:ℝ)+t+1-(1-o.B) = i+(t+o.B) by ring,R,G,G,mul_div_assoc]
  rw [he]
  exact hh

private theorem majorant_neg (o : Offsets) (a l : ℝ) (hv : v ∈ Ioo 0 o.B)
    (m : ℕ) : Bound (powWeight v) (fun i => o.majorant a m (-(i+l))) := by
  have hh := betaAbs_bound (1-a-l+m) o.beta_range hv.1 (by linarith [hv.2])
  have he : (fun i : ℕ => o.majorant a m (-(i+l))) =
      betaAbs (1-o.B) (1-a-l+m) := by
    funext i
    rw [majorant,show 1-a+-((i:ℝ)+l)+m = 1-a-l+m-i by ring]
    rfl
  rw [he]
  exact hh

private theorem majorant_family (ha : o.Family a) (hl : o.Family l)
    (hv : v ∈ Ioo 0 o.B) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, ∀ z : ℝ, z = i+l ∨ z = -(i+l) →
      |o.majorant a m z| ≤ C * powWeight v i := by
  obtain ⟨A,hA,h⟩ := majorant_pos ha hl hv.2 m
  obtain ⟨B,hB,k⟩ := o.majorant_neg a l hv m
  refine ⟨max A B,le_max_of_le_left hA,fun i z hz => ?_⟩
  have hp : 0 ≤ powWeight v i := (rpow_pos_of_pos (J_pos _) _).le
  rcases hz with rfl|rfl
  · exact (h i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  exact (k i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

theorem majorant_valid (ha : o.Family a) (hv : v ∈ Ioo 0 o.B) (m : ℕ) :
    o.Valid v (o.majorant a m) := by
  obtain ⟨A,hA,h⟩ := majorant_family ha o.low hv m
  obtain ⟨B,_,k⟩ := majorant_family ha o.high hv m
  refine ⟨max A B,le_max_of_le_left hA,fun i z hz => ?_⟩
  obtain ⟨l,h1,h2⟩ := hz
  have hp := (rpow_pos_of_pos (J_pos i) (-v)).le
  rcases h1 with rfl|rfl
  · exact (h i z h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  exact (k i z h2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

end Offsets

end Quench.Tower
end
