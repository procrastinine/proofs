module

public import Squeezing.GraphSpinQuenchWords

@[expose] public section

/-!
# Multiplicity of paths leading to the same three-spin output
-/

noncomputable section
namespace Squeezing.GraphSpin.Quench
open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
  GraphDynamics Conjecture GibbsSymmetry
open scoped InnerProductSpace
open Finset
open Complex (I)
open Sharp (bilinear)
open WeightedTorque (spin_total)

variable {N : ℕ} {T U D : Mat N} {A B : Single} {i j k : Fin N}

open Radius (ket_up)
open Exchange HybridProduct

def hit (b : Config N) (i j k : Fin N) : ℝ :=
  if i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ b = three i j k then 1 else 0

theorem hit_sq (b : Config N) (i j k : Fin N) : hit b i j k ^ 2 = hit b i j k := by
  unfold hit
  split <;> norm_num

theorem hit_nonneg (b : Config N) (i j k : Fin N) : 0 ≤ hit b i j k :=
  (sq_nonneg _).trans_eq (hit_sq _ _ _ _)

theorem hit_sum (i j k : Fin N) : ∑ b : Config N, hit b i j k ≤ 1 := by
  refine le_trans (b:=∑ b : Config N, if b=three i j k then (1:ℝ) else 0) ?_ (by simp)
  exact sum_le_sum fun b _ => by unfold hit; split_ifs <;> grind

theorem three_false (hij : i ≠ j) (hik : i ≠ k) : three i j k i = false := by
  simp [three,double,single,ChainOperators.flip,hij,hik]

theorem not_single (i j k l : Fin N) : hit (single l) i j k = 0 := by
  rw [hit,ite_eq_right]
  rintro ⟨hij,hjk,hik,h⟩
  have hi := congrFun h i
  rw [three_false hij hik] at hi
  have hl : i=l := by
    by_contra he
    simp [single,ChainOperators.flip,he] at hi
  subst l
  have hj := congrFun h j
  simp [single,three,double,ChainOperators.flip,Ne.symm hij,hjk] at hj

theorem suffix_count (b : Config N) (i : Fin N) : ∑ j, ∑ k, hit b i j k ≤ 2 := by
  by_cases hh : ∃ j k : Fin N, j ≠ k ∧ b = three i j k
  · obtain ⟨j,k,hjk,rfl⟩ := hh
    have he (l r : Fin N) : hit (three i j k) i l r ≤
        (if l=j then (if r=k then (1:ℝ) else 0) else 0) +
        (if l=k then (if r=j then (1:ℝ) else 0) else 0) := by
      unfold hit
      split
      · next h =>
          have hh := (double_iff hjk l r).mp ((ChainOperators.flip i).injective h.2.2.2)
          split_ifs <;> grind
      split_ifs <;> norm_num
    apply (sum_le_sum (s:=univ) fun l _ => sum_le_sum (s:=univ) fun r _ => he l r).trans
    simp only [sum_add_distrib]
    rw [sum_comm,sum_comm (f:=fun l r => if l=k then
      (if r=j then (1:ℝ) else 0) else 0)]
    simp
    norm_num
  have he (j k : Fin N) : hit b i j k = 0 := by
    rw [hit,ite_eq_right]
    exact fun h => hh ⟨j,k,h.2.1,h.2.2.2⟩
  simp [he]

theorem hit_count (b : Config N) : ∑ i, ∑ j, ∑ k, hit b i j k ≤ 6 := by
  by_cases hh : ∃ i j k : Fin N, b = three i j k
  · obtain ⟨i,j,k,rfl⟩ := hh
    have he (l : Fin N) : ∑ r, ∑ s, hit (three i j k) l r s ≤
        (if l=i then (2:ℝ) else 0) + (if l=j then 2 else 0) + (if l=k then 2 else 0) := by
      by_cases hl : l=i ∨ l=j ∨ l=k
      · apply (suffix_count _ _).trans
        split_ifs <;> grind
      push Not at hl
      have hz (r s : Fin N) : hit (three i j k) l r s = 0 := by
        rw [hit,ite_eq_right]
        rintro ⟨hr,_,hs,h⟩
        have hh := congrFun h l
        rw [three_false hr hs] at hh
        simp [three,double,single,ChainOperators.flip,hl.1,hl.2.1,hl.2.2] at hh
      simp [hz,hl.1,hl.2.1,hl.2.2]
    apply (sum_le_sum (s:=univ) fun l _ => he l).trans
    norm_num [sum_add_distrib]
  have he (i j k : Fin N) : hit b i j k = 0 := by
    rw [hit,ite_eq_right]
    exact fun h => hh ⟨i,j,k,h.2.2.2⟩
  simp [he]

end Squeezing.GraphSpin.Quench
