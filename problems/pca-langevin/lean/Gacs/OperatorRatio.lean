import Gacs.OperatorWeights

/-!
# Changing a local readout in the presence of a quantum environment

Changing one measurement leaves the normalized contributions unchanged
unless a disturbance touches the measured location. This gives an order
comparison on the joint input, before evaluating on any state.
-/

open Finset Real
noncomputable section
namespace Gacs.LocalWeights.Footprints

variable {V : Type*} [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V]
    {ι X : Type*} [DecidableEq ι] [DecidableEq X]
    {P : Footprints ι X} {w v : Finset ι → V}

theorem compare_operator_product (hw : P.control.Operator w) (hv : P.control.Operator v)
    {x : X} (he : ∀ A, (∀ i ∈ A, x ∉ P.F i) → w A = v A) (L : Finset ι) :
    Z w L ≤ (∏ j ∈ L, P.toll x j) • Z v L := by
  induction L using strongInductionOn with
  | _ L ih =>
    by_cases ht : ∃ j ∈ L, x ∈ P.F j
    · obtain ⟨j,hj,hx⟩ := ht
      have h := ih (L.erase j) (erase_ssubset hj)
      have hu := (hw.deletion (notMem_erase j L)).2
      have hl := (hv.deletion (notMem_erase j L)).1
      rw [insert_erase hj] at hu hl
      rw [← mul_prod_erase _ _ hj]
      have hr := P.r_nonneg j
      have hp : 0 ≤ ∏ a ∈ L.erase j, P.toll x a :=
        le_trans zero_le_one (one_le_prod₀ fun a _ => P.toll_ge x a)
      have hz := (hv.controlled (L.erase j)).1
      calc
        _ ≤ (1 + P.r j) • Z w (L.erase j) := hu
        _ ≤ _ := smul_le_smul_of_nonneg_left h (by linarith : 0 ≤ 1 + P.r j)
        _ ≤ (P.toll x j * (1 - P.r j)) •
            ((∏ a ∈ L.erase j, P.toll x a) • Z v (L.erase j)) :=
          smul_le_smul_of_nonneg_right (P.pay_cell hx) (smul_nonneg hp hz)
        _ = (P.toll x j * ∏ a ∈ L.erase j, P.toll x a) •
            ((1 - P.r j) • Z v (L.erase j)) := by rw [← mul_smul,← mul_smul,mul_right_comm]
        _ ≤ _ := smul_le_smul_of_nonneg_left hl
          (mul_nonneg (le_trans zero_le_one (P.toll_ge x j)) hp)
    · have hh : Z w L = Z v L := by
        rw [Z_eq, Z_eq]
        exact sum_congr rfl fun A hA =>
          he A fun i hi hx => ht ⟨i,mem_powerset.mp hA hi,hx⟩
      rw [hh]
      conv => lhs; rw [← one_smul ℝ (Z v L)]
      exact smul_le_smul_of_nonneg_right
        (one_le_prod₀ fun j _ => P.toll_ge x j) (hv.controlled L).1

theorem compare_operator (hw : P.control.Operator w) (hv : P.control.Operator v)
    {x : X} (he : ∀ A, (∀ i ∈ A, x ∉ P.F i) → w A = v A) (L : Finset ι) :
    Z w L ≤ exp (4 * P.δ) • Z v L :=
  (compare_operator_product hw hv he L).trans
    (smul_le_smul_of_nonneg_right (P.toll_le x L) (hv.controlled L).1)

/-- The index set can vary with the tested sites by including unused
disturbances with zero contribution. -/
theorem compare_region {W : Finset X → Finset ι → V}
    (hw : ∀ s, P.control.Operator (W s))
    (he : ∀ s x A, x ∉ s → (∀ i ∈ A, x ∉ P.F i) → W (insert x s) A = W s A)
    (L : Finset ι) (s : Finset X) :
    Z (W s) L ≤ (exp (4 * P.δ))^s.card • Z (W ∅) L := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx,pow_succ',mul_smul]
    exact (compare_operator (hw _) (hw _) (x := x) (fun A => he s x A hx) L).trans
      (smul_le_smul_of_nonneg_left ih (exp_pos _).le)

end Gacs.LocalWeights.Footprints
