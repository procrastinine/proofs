module

public import Quench.FK.Mixing

/-!
# Collective spins detect arbitrary block correlations

When the same centred one-colour function is summed on both blocks, the
two-point identity sums without cancellation. The resulting collective
correlation controls every bounded function of either block, even when
the two functions have no colour symmetry.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts

variable {I J V E C : Type*} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V]
  [Fintype C] [Nonempty C] [DecidableEq C]

def magnetization (σ : C → ℝ) (a : I → C) := ∑ i, σ (a i)

def spinVariance (σ : C → ℝ) := (∑ a, σ a * σ a) / q C

omit [DecidableEq C] in
theorem variance_pos {σ : C → ℝ} (h : σ ≠ 0) : 0 < spinVariance σ := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  exact div_pos (sum_pos' (fun i _ => mul_self_nonneg _)
    ⟨a,mem_univ _,mul_self_pos.mpr ha⟩) (Nat.cast_pos.mpr Fintype.card_pos)

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E)
  (x : I → V) (y : J → V) {σ : C → ℝ}

omit [Nonempty C] in
theorem spin_mean_sum (F : I → (V → C) → ℝ) :
    P.spinMean r T (fun c => ∑ i, F i c) = ∑ i, P.spinMean r T (F i) := by
  simp only [spinMean, spinTotal, colour_quotient, mul_sum, div_eq_mul_inv, sum_mul]
  rw [sum_comm]

theorem spin_centred (hc : P.q = Potts.q C) (hσ : ∑ a, σ a = 0) (v : V) :
    P.spinMean r T (fun c => σ (c v)) = 0 := by
  rw [edwards_sokal _ _ _ hc, ← P.mean_const r T 0]
  refine P.mean_congr r T fun ω _ => ?_
  rw [one_colour, hσ, zero_div]

theorem magnetization_mean (hc : P.q = Potts.q C) (hσ : ∑ a, σ a = 0) :
    P.spinMean r T (fun c => magnetization σ (c ∘ x)) = 0 := by
  simp only [magnetization, Function.comp_apply, spin_mean_sum, P.spin_centred r T hc hσ,
    sum_const_zero]

theorem magnetization_pair (hc : P.q = Potts.q C) (hσ : ∑ a, σ a = 0) :
    P.spinMean r T (fun c => magnetization σ (c ∘ x) * magnetization σ (c ∘ y)) =
      spinVariance σ * ∑ i, ∑ j, P.prob r T (x i,y j) := by
  unfold magnetization
  simp only [Function.comp_apply, sum_mul]
  simp only [mul_sum, spin_mean_sum, P.spin_pair r T hc _ _ σ σ hσ, spinVariance]

theorem magnetization_cov (hc : P.q = Potts.q C) (hσ : ∑ a, σ a = 0) :
    P.spinCov r T (fun c => magnetization σ (c ∘ x)) (fun c => magnetization σ (c ∘ y)) =
      spinVariance σ * ∑ i, ∑ j, P.prob r T (x i,y j) := by
  rw [spinCov, P.magnetization_pair r T x y hc hσ,
    P.magnetization_mean r T x hc hσ, zero_mul, sub_zero]

theorem collective_bound [DecidableEq E] (hc : P.q = Potts.q C) (hq : 2 ≤ P.q)
    (hσ : ∑ a, σ a = 0) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    {f : (I → C) → ℝ} {g : (J → C) → ℝ} (hf : ∀ c, |f c| ≤ A) (hg : ∀ c, |g c| ≤ B) :
    spinVariance σ * |P.spinCov r T (fun c => f (c ∘ x)) (fun c => g (c ∘ y))| ≤
      (2 + 2 * (Fintype.card I : ℝ) * Fintype.card J) * A * B *
        P.spinCov r T (fun c => magnetization σ (c ∘ x)) (fun c => magnetization σ (c ∘ y)) := by
  have hv : 0 ≤ spinVariance σ := div_nonneg
    (sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  rw [P.magnetization_cov r T x y hc hσ, mul_left_comm _ (spinVariance σ)]
  exact mul_le_mul_of_nonneg_left (P.spin_mixing r T x y hc hq ha hb hf hg) hv

end Model

end Quench.FK
