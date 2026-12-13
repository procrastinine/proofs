module

public import Squeezing.GraphSpinSparseRows
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Equivalent bounds for the ordered entries in a row
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {B X Z : Mat N} {C η q : ℝ}

/-- Each row may use its own ordering. Sorting by decreasing absolute
value gives such an ordering whenever the set bound holds. -/
def Ranked (B : Mat N) (C η : ℝ) :=
  ∀ i, ∃ e : Equiv.Perm (Fin N), ∀ k, |B i (e k)| ≤
    C/(N:ℝ)^η*((k.val:ℝ)+1)^(η-1)

theorem Rows.rank (h : Rows B C η) (i : Fin N) (e : Equiv.Perm (Fin N))
    (he : Antitone (fun j => |B i (e j)|)) (k : Fin N) :
    |B i (e k)| ≤ C/(N:ℝ)^η*((k.val:ℝ)+1)^(η-1) := by
  have hh := h.mass i ((Iic k).map e.toEmbedding)
  rw [sum_map,card_map,Fin.card_Iic,Nat.cast_add,Nat.cast_one] at hh
  have ht : ∑ _j ∈ Iic k, |B i (e k)| ≤ ∑ j ∈ Iic k, |B i (e j)| :=
    sum_le_sum fun j hj => he (mem_Iic.mp hj)
  rw [sum_const,Fin.card_Iic,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at ht
  rw [Real.rpow_sub_one (by positivity : (k.val:ℝ)+1 ≠ 0),←mul_div_assoc,le_div_iff₀
    (by positivity),mul_comm]
  exact ht.trans hh

theorem Rows.ranked (h : Rows B C η) : Ranked B C η := by
  intro i
  exact ⟨Tuple.sortDesc (fun j => |B i j|),h.rank i _ (Tuple.antitone_sortDesc (fun j => |B i j|))⟩

private theorem rank_step {m : ℝ} (hm : 1 ≤ m) (hη : 0 ≤ η) (hu : η ≤ 1) :
    η*m^(η-1) ≤ m^η - (m-1)^η := by
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have hh : -1 ≤ -(1/m) := neg_le_neg (div_le_self zero_le_one hm)
  have ht := rpow_one_add_le_one_add_mul_self hh hη hu
  rw [show 1+-(1/m) = (m-1)/m by field_simp; ring,
    Real.div_rpow (sub_nonneg.mpr hm) hm'.le,div_le_iff₀ (by positivity)] at ht
  rw [Real.rpow_sub_one hm'.ne']
  linear_combination ht

private theorem Ranked.smallest (h : Ranked B C η) (hc : 0 ≤ C) (hu : η ≤ 1)
    (i : Fin N) {I : Finset (Fin N)} (hi : I.Nonempty) :
    ∃ j ∈ I, |B i j| ≤ C/(N:ℝ)^η * (I.card:ℝ)^(η-1) := by
  obtain ⟨e,he⟩ := h i
  obtain ⟨j,hj,hm⟩ := I.exists_max_image e.symm hi
  have ht : I.map e.symm.toEmbedding ⊆ Iic (e.symm j) := by
    intro k hk
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hk
    exact mem_Iic.mpr (hm l hl)
  have hb := card_le_card ht
  rw [card_map,Fin.card_Iic] at hb
  have hk := he (e.symm j)
  rw [Equiv.apply_symm_apply] at hk
  refine ⟨j,hj,hk.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (card_pos.mpr hi))
    (by exact_mod_cast hb) (sub_nonpos.mpr hu)

theorem Ranked.rows (h : Ranked B C η) (hc : 0 ≤ C) (hη : 0 < η) (hu : η ≤ 1) :
    Rows B (C/η) η := by
  intro i I
  have hh : ∑ j ∈ I, |B i j| ≤ C/(N:ℝ)^η/η*(I.card:ℝ)^η := by
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      rcases I.eq_empty_or_nonempty with he|hi
      · rw [he,sum_empty]; positivity
      obtain ⟨j,hj,hb⟩ := h.smallest hc hu i hi
      have he := ih (I.erase j) (erase_ssubset hj)
      have hI : 1 ≤ I.card := card_pos.mpr hi
      rw [card_erase_of_mem hj,Nat.cast_sub hI,Nat.cast_one] at he
      have hl := mul_le_mul_of_nonneg_left (rank_step
        (by exact_mod_cast hI : (1:ℝ)≤I.card) hη.le hu)
        (by positivity : (0:ℝ) ≤ C/(N:ℝ)^η/η)
      rw [←mul_assoc,div_mul_cancel₀ _ hη.ne'] at hl
      rw [←sum_erase_add I _ hj]
      linear_combination he + hb + hl
  rw [Real.div_rpow (by positivity) (by positivity)]
  exact hh.trans_eq (by ring)

theorem ranks_iff_rows (hη : 0 < η) (hu : η ≤ 1) :
    (∃ C : ℝ, 0 < C ∧ Ranked B C η) ↔ (∃ C : ℝ, 0 < C ∧ Rows B C η) := by
  constructor
  · rintro ⟨C,hc,h⟩
    exact ⟨C/η,div_pos hc hη,h.rows hc.le hη hu⟩
  rintro ⟨C,hc,h⟩
  exact ⟨C,hc,h.ranked⟩

end Squeezing.GraphSpin.Sparse
