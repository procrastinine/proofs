import Kpz.ThermalPressure.LazyCellPaired
import Kpz.ThermalPressure.LazyCellCompact
import Kpz.ThermalState.FusionExpansion

/-!
# Uniform adjoint gap for a split pair on odd cells
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily Kpz.Lax
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Kpz.Profile.Casimir
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.HalfLine

namespace OddCell

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {M B X Y Z : Matrix α α ℂ} {r D c ε : ℝ}

open Kpz.Yangian Kpz.Rows Kpz.Rows.Gate Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open Kpz.Yangian.Cells

variable {d m j : ℕ} [NeZero d] {R : Gate α d}

local notation "C" => Kpz.ThermalCurrent.Quadratic.singleton


open RectangleModule Kpz.ThermalState.Fusion

variable {a s : ℕ}

omit [NeZero d] [Nonempty α] in
lemma gap_increase {N : ℕ} {A : Fin N → Matrix α α ℂ} {u v : ℝ}
    (h : AdjointGap R A u) (hle : u ≤ v) : AdjointGap R A v :=
  fun F hf X hx => (h F hf X hx).trans
    (mul_le_mul_of_nonneg_right hle (normalizedHS_nonneg _))

theorem paired_small (P : RectangleModule α d a s) (ha₀ : 1 ≤ a)
    (ha : a < d) (hs : 1 ≤ s) (m : ℕ) [NeZero m] :
    ∃ K : ℝ, 0 < K ∧ ∀ u t : ℝ, ∀ ht : |t| ≤ 1,
      halfWidth a s + |u| ≤ threshold m →
      AdjointGap (cellGate (P.pairedAsGate ha₀ ha hs u t ht) m)
        (spins P.chargeTensor) K := by
  have hb := (paired_brackets P ha₀ ha hs 0 0 (by norm_num)).1
  obtain ⟨K,hK,h⟩ := compact_gap P.chargeTensor (36*threshold m) hb
    (P.chargeTensor_covariant ha 0).zero (by linarith [threshold_one m]) m
  refine ⟨K,hK,fun u t ht hU => h _ (tensor_turn
    (paired_brackets P ha₀ ha hs u t ht).2) ?_⟩
  exact gap_increase (adjoint_gap_paired P ha₀ ha hs u t ht)
    (mul_le_mul_of_nonneg_left hU (by norm_num))

omit [NeZero d] in
lemma row_lt (i : RowIndex d) : i.1.val+1 < d := by have h := i.1.isLt; omega

omit [NeZero d] in
lemma width_radius (i : RowIndex d) (u : ℝ) :
    halfWidth (i.1.val+1) (i.2+1) + |u| ≤ (1+d:ℝ) * (width i + |u|) := by
  have hw : ((i.1.val+1:ℕ):ℝ) ≤ d := by exact_mod_cast (row_lt i).le
  rw [halfWidth]
  have hf : ((i.2+1:ℕ):ℝ) = width i := by simp [Kpz.ThermalState.Fusion.width]
  rw [hf]
  nlinarith [width_one i,abs_nonneg u,Nat.cast_nonneg (α:=ℝ) d]

lemma gap_one {N : ℕ} {A : Fin N → Matrix α α ℂ} {u : ℝ}
    (h : AdjointGap R A u) : AdjointGap (cellGate R 1) A u := by
  intro F hF X hX
  have hb := h F hF X hX
  have he : size (cellGate R 1) (F X) = size R (F X) := by
    apply (sq_eq_sq₀ size_nonneg size_nonneg).mp
    rw [cell_size_sq,size_formula,pow_one]
  rw [size_factor,he,← size_factor]
  exact hb

variable {ι : RowIndex d → Type} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]

/-- Every odd grouping length is allowed, in particular an arbitrary odd
length exceeding the interaction range. The constant does not depend on
the auxiliary width, real centre or distance to fusion. -/
theorem paired_gap (P : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1))
    (m : ℕ) [NeZero m] (ho : Odd m) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (i : RowIndex d) (u t : ℝ) (ht : |t| ≤ 1),
      AdjointGap (cellGate ((P i).pairedAsGate (Nat.succ_pos _) (row_lt i) (Nat.succ_pos _)
        u t ht) m) (spins (P i).chargeTensor) (K*(width i+|u|)) := by
  choose b hb h using fun i => paired_small (P i) (Nat.succ_pos _) (row_lt i) (Nat.succ_pos _) m
  obtain ⟨N,hN⟩ := exists_nat_gt (2*threshold m)
  let D := (univ : Finset (Fin (d-1))) ×ˢ range N
  let K := 1 + (cost m + 36)*(1+d:ℝ) + ∑ i ∈ D, b i
  have hD : 0 ≤ ∑ i ∈ D, b i := Finset.sum_nonneg fun i _ => (hb i).le
  have hc := cost_pos m
  have h₀ : 0 ≤ (cost m+36)*(1+d:ℝ) := by positivity
  have hK : 1 ≤ K := by unfold K; linarith
  refine ⟨K,hK,?_⟩
  intro i u t ht
  have hx : 1 ≤ width i+|u| := by linarith [width_one i,abs_nonneg u]
  by_cases hl : threshold m ≤ halfWidth (i.1.val+1) (i.2+1) + |u|
  · have hd : (cost m + 36)*(halfWidth (i.1.val+1) (i.2+1) + |u|) ≤ K * (width i+|u|) := by
      refine (mul_le_mul_of_nonneg_left (width_radius i u) (by positivity :
        0 ≤ cost m + 36)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold K; linarith) (by linarith)
    have hw := width_ge_one (Nat.succ_pos i.1.val) (Nat.succ_pos i.2)
    have hw' : 0 ≤ halfWidth (i.1.val+1) (i.2+1)+|u| := by linarith [abs_nonneg u]
    by_cases hm : 2 ≤ m
    · apply gap_increase (paired_large (P i) (Nat.succ_pos _) (row_lt i)
        (Nat.succ_pos _) u t ht m hm ho hl)
      exact (mul_le_mul_of_nonneg_right (by linarith : cost m ≤ cost m+36) hw').trans hd
    have h1 : m = 1 := by have := NeZero.pos m; omega
    subst m
    apply gap_increase (gap_one (adjoint_gap_paired (P i) (Nat.succ_pos _) (row_lt i)
      (Nat.succ_pos _) u t ht))
    exact (mul_le_mul_of_nonneg_right (by linarith : (36:ℝ) ≤ cost 1+36) hw').trans hd
  have hi : i ∈ D := by
    refine mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [halfWidth] at hl
    push_cast at hl
    linarith [abs_nonneg u,Nat.cast_nonneg (α:=ℝ) i.1.val]
  have hk : b i ≤ K := by
    have hi' := single_le_sum (f:=b) (fun i _ => (hb i).le) hi
    unfold K
    linarith
  exact gap_increase (h i u t ht (le_of_not_ge hl))
    (hk.trans (le_mul_of_one_le_right (by linarith) hx))


end OddCell

end Kpz.ThermalPressure.HalfLine
