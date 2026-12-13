module

public import Mbl.Counting.BallisticCurrent
public import Mbl.Counting.BallisticSwaps

/-!
# An exchange chain with a uniform field

For a spin-1/2 exchange chain with a field that commutes with every
adjacent swap, the time derivative of the sum of the local currents
is exactly one quarter of the difference of the two endpoint swaps.
The calculation applies to all matrix representations of the swap relations.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Ballistic

open Matrix Finset MeasureTheory Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Fintype K] [DecidableEq K]
    {P : ℕ → Matrix K K ℂ} {n : ℕ} {F : Matrix K K ℂ}

/-- A Heisenberg coupling written as a linear combination of the swap and identity. -/
def bond (x : Matrix K K ℂ) := (1/2:ℂ) • x - (1/4:ℂ) • (1 : Matrix K K ℂ)

/-- The exchange Hamiltonian with n+1 bonds and a field F. -/
def exchange (P : ℕ → Matrix K K ℂ) (n : ℕ) (F : Matrix K K ℂ) :=
    (∑ i ∈ range (n+1), bond (P i)) + F

/-- The unweighted sum of the internal three-site currents. -/
def current (P : ℕ → Matrix K K ℂ) (n : ℕ) :=
    ∑ i ∈ range n, flux (bond (P i)) (bond (P (i+1)))

theorem flux_bonds (x y : Matrix K K ℂ) :
    flux (bond x) (bond y) = (Complex.I/4) • ⁅x,y⁆ := by
  change Complex.I • ⁅bond x,bond y⁆ = _
  have h (z : Matrix K K ℂ) : ⁅(1 : Matrix K K ℂ),z⁆ = 0 := by
    simp [Ring.lie_def]
  have g (z : Matrix K K ℂ) : ⁅z,(1 : Matrix K K ℂ)⁆ = 0 := by
    simp [Ring.lie_def]
  rw [bond,sub_lie,smul_lie,smul_lie,h,smul_zero,sub_zero,bond,lie_sub,
    lie_smul,lie_smul,g,smul_zero,sub_zero,smul_smul,smul_smul]
  congr 1
  ring

theorem current_eq (P : ℕ → Matrix K K ℂ) (n : ℕ) :
    current P n = (Complex.I/4) • ∑ i ∈ range n, ⁅P i,P (i+1)⁆ := by
  simp only [current,flux_bonds,smul_sum]

theorem exchange_bracket (P : ℕ → Matrix K K ℂ) (n : ℕ) (F Z : Matrix K K ℂ) :
    ⁅exchange P n F,Z⁆ = (1/2:ℂ) • ⁅∑ i ∈ range (n+1), P i,Z⁆ + ⁅F,Z⁆ := by
  have h : ⁅(1 : Matrix K K ℂ),Z⁆ = 0 := by simp [Ring.lie_def]
  simp only [exchange,add_lie,sum_lie,bond,sub_lie,smul_lie,h,smul_zero,sub_zero,smul_sum]

/-- No contribution in the interior survives, with the exact normalization
for spin 1/2. This also allows a uniform field of arbitrary strength. -/
theorem Swaps.boundary (h : Swaps P n) (hf : ∀ i ≤ n, Commute F (P i)) :
    flux (exchange P n F) (current P n) = (1/4:ℂ) • (P 0 - P n) := by
  have hF : ⁅F, ∑ i ∈ range n, ⁅P i,P (i+1)⁆⁆ = 0 := by
    rw [lie_sum]
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [leibniz_lie,commute_iff_lie_eq.mp (hf i hi'.le),
      commute_iff_lie_eq.mp (hf (i+1) hi'),zero_lie,lie_zero,add_zero]
  change Complex.I • ⁅exchange P n F,current P n⁆ = _
  rw [current_eq,lie_smul,exchange_bracket,hF,add_zero,h.telescoping,two_smul,
    ← two_smul ℂ,smul_smul,smul_smul,smul_smul,← neg_sub (P 0),smul_neg,← neg_smul]
  congr 1
  linear_combination -1/4 * Complex.I_sq

/-- A bound on the boundary derivative independent of the length and field. -/
theorem Swaps.boundary_norm [Nonempty K] (h : Swaps P n) (hf : ∀ i ≤ n, Commute F (P i))
    (hu : ∀ i ≤ n, P i ∈ unitary (Matrix K K ℂ)) :
    ‖flux (exchange P n F) (current P n)‖ ≤ 1/2 := by
  rw [h.boundary hf,norm_smul]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
  rw [CStarRing.norm_of_mem_unitary (hu 0 (Nat.zero_le _)),
    CStarRing.norm_of_mem_unitary (hu n le_rfl)]
  norm_num

private theorem bond_commute {x y : Matrix K K ℂ} (h : Commute x y) :
    Commute (bond x) y := by
  rw [commute_iff_lie_eq,bond,sub_lie,smul_lie,smul_lie,commute_iff_lie_eq.mp h]
  simp [Ring.lie_def]

/-- For a left energy ending at bond k, only the commutator of the next bond
with bond k and with the left field G contributes to the cut current. -/
theorem Swaps.cut {k : ℕ} {G : Matrix K K ℂ} (h : Swaps P n) (hk : k < n)
    (hf : ∀ i ≤ k, Commute F (P i)) (hfg : Commute F G)
    (hg : ∀ i ≤ n, i ≠ k+1 → Commute G (P i)) :
    flux (exchange P n F) (exchange P k G) =
      -flux (bond (P k)) (bond (P (k+1))) + flux (bond (P (k+1))) G := by
  let L := ∑ i ∈ range (k+1), bond (P i)
  have hF : ⁅F,L⁆ = 0 := by
    unfold L
    rw [lie_sum]
    exact sum_eq_zero fun i hi => commute_iff_lie_eq.mp
      (bond_commute (hf i (by simpa using mem_range.mp hi)).symm).symm
  have hG : ⁅L,G⁆ = 0 := by
    unfold L
    rw [sum_lie]
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    exact commute_iff_lie_eq.mp (bond_commute (hg i (by omega) (by omega)).symm)
  have h₁ (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j+1 < i) :
      ⁅bond (P i),bond (P j)⁆ = 0 :=
    commute_iff_lie_eq.mp (bond_commute (bond_commute (h.far _ _ hj hi)).symm)
  have h₂ : ⁅bond (P (k+1)),L⁆ = ⁅bond (P (k+1)),bond (P k)⁆ := by
    unfold L
    rw [lie_sum]
    refine sum_eq_single_of_mem k (by simp) fun j hj hjk => ?_
    have hj' := mem_range.mp hj
    exact h₁ _ hk j (by omega)
  have h₃ : ⁅∑ i ∈ Ico (k+1) (n+1), bond (P i),L+G⁆ = ⁅bond (P (k+1)),L+G⁆ := by
    rw [sum_lie]
    refine sum_eq_single_of_mem (k+1) (by simp [hk]) fun i hi hik => ?_
    have hi' := mem_Ico.mp hi
    rw [lie_add,commute_iff_lie_eq.mp (bond_commute (hg i (by omega) hik).symm),add_zero]
    unfold L
    rw [lie_sum]
    refine sum_eq_zero fun j hj => ?_
    have hj' := mem_range.mp hj
    exact h₁ _ (by omega) j (by omega)
  change Complex.I • ⁅exchange P n F,L+G⁆ = _
  rw [exchange,← sum_range_add_sum_Ico _ (Nat.succ_le_succ hk.le)]
  change Complex.I • ⁅L+_+F,L+G⁆ = _
  rw [add_lie,add_lie,h₃,lie_add,lie_self,hG,lie_add F,hF,commute_iff_lie_eq.mp hfg,
    lie_add,h₂,← lie_skew (bond (P (k+1))) (bond (P k))]
  simp only [add_zero,zero_add,smul_add,smul_neg]
  rfl

end Mbl.Counting.Ballistic
