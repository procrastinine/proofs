module

public import Quench.Potts.ArcRead

/-!
# Parseval bounds on marked sums and their differences

Translation phases have unit norm. A symmetric majorant on the two
indices therefore reduces to a single trace because each row of the
squared spin matrix has mass at most the squared norm of the spin.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real Arc SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} [NeZero n] {m k d h : ℕ} {l t u A B : ℝ} {P : Bulk l}
  {S : RowSpectrum C n} {f : C → ℝ}
  (ho : S.Orthonormal) (hf : ∀ c, (f c)^2 ≤ A)

local notation "X" => (Fin n → C)
local notation "Ω" => ringVacuum C n

include ho hf

omit [Nonempty C] in
theorem Orthonormal.weight_left (U : X → ℝ) (hU : ∀ i, 0 ≤ U i) :
    ∑ i, ∑ b, U i * ‖S.spin f i b‖^2 ≤ A * ∑ i, U i := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum,mul_comm A]
  exact mul_le_mul_of_nonneg_left (ho.spin_row f hf i) (hU i)

omit [Nonempty C] in
theorem Orthonormal.weight_right (U : X → ℝ) (hU : ∀ i, 0 ≤ U i) :
    ∑ i, ∑ b, U b * ‖S.spin f i b‖^2 ≤ A * ∑ i, U i := by
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) (ho.weight_left hf U hU)
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  rw [spin,S.entry_swap,norm_star]
  rfl

theorem Orthonormal.marked_bound (j : Fin n) (U : X → ℝ) (hU : ∀ i, 0 ≤ U i)
    (hB : 0 ≤ B) (W : X → X → ℝ) (hW : ∀ i b, |W i b| ≤ B * (U i + U b)) :
    ‖S.markedSum f j W‖ ≤ 2 * A * B * ∑ i, U i := by
  calc
    _ ≤ ∑ i, ∑ b, B * ((U i + U b) * ‖S.spin f i b‖^2) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_))
      rw [norm_mul,norm_star,norm_pow,S.ratio_norm,one_pow,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖S.spin f i b‖),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hW i b) (sq_nonneg _)
    _ ≤ B * (A * (∑ i, U i) + A * (∑ i, U i)) := by
      simp only [← Finset.mul_sum,add_mul,sum_add_distrib]
      simpa only [← Finset.mul_sum] using mul_le_mul_of_nonneg_left
        (add_le_add (ho.weight_left hf U hU) (ho.weight_right hf U hU)) hB
    _ = _ := by ring

theorem Orthonormal.cold_bound (j : Fin n) (l : ℝ) (m k : ℕ) :
    ‖S.markedSum f j (fun i b => S.cold l m i * S.cold l k b)‖ ≤
      2 * A * S.squareSize l (m+k) := by
  rw [← mul_one (2*A),show S.squareSize l (m+k) = ∑ i, S.cold l (m+k) i from rfl]
  refine ho.marked_bound hf j _ (S.cold_nonneg _ _) zero_le_one _ fun i b => ?_
  rw [abs_of_nonneg (mul_nonneg (S.cold_nonneg _ _ _) (S.cold_nonneg _ _ _)),one_mul]
  unfold cold
  have hi := (S.line i).square_nonneg Ω l
  have hb := (S.line b).square_nonneg Ω l
  rcases le_total ((S.line i).square Ω l) ((S.line b).square Ω l) with H|H
  · refine le_trans ?_ (le_add_of_nonneg_left (pow_nonneg hi _))
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hi H m) (pow_nonneg hb _)
  refine le_trans ?_ (le_add_of_nonneg_right (pow_nonneg hb _))
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb H k) (pow_nonneg hi _)

theorem Orthonormal.marked_difference (D : Calibrated C P) (j : Fin n)
    (hn : 0 < n) (hd : 0 < d) (hm : m ≤ n) (hk : k ≤ n)
    (ht : 0 ≤ t) (ht' : |t-m| ≤ 3) (hu : 0 ≤ u) (hu' : |u-k| ≤ 3)
    (hh : h ≤ retained d m + retained d k) :
    ‖S.markedSum f j (fun i b => S.cold l m i * S.cold l k b) -
      S.markedSum f j (fun i b => S.hot l t i * S.hot l u b)‖ ≤
        2 * A * pairCost d m k * ∑ i, S.both l h i := by
  rw [markedSum_sub]
  exact ho.marked_bound hf j _ (S.both_nonneg _ _) (pairCost_pos _ _ _).le _
    (S.product_difference D hn hd hm hk ht ht' hu hu' hh)

end Quench.Potts.RowSpectrum
