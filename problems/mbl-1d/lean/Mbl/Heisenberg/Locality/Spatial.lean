module

public import Mbl.Heisenberg.Locality.Average

/-!
# Removing the boundary strip

For fixed separation the infinite-volume profile approximates the finite
one whenever the evolved spin is sufficiently far from the ends. The
remaining sites contribute at most twice the fraction of sites in those
two boundary strips. The estimate does not require positivity of the
individual correlations.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator

open Filter MeasureTheory
open scoped Topology

namespace Locality

theorem card_box (n : ℕ) : (box n).card = 2*n + 1 := by
  rw [box, Int.card_Icc]
  omega

theorem card_box_pos (n : ℕ) : 0 < ((box n).card : ℝ) := by
  rw [card_box]
  positivity

theorem card_box_tendsto : Tendsto (fun n : ℕ => ((box n).card : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  rw [card_box]
  exact_mod_cast show n ≤ 2*n+1 by omega

private theorem interior {n k : ℕ} (hk : k ≤ n) {j : ℤ} (hj : j ∈ box (n-k)) :
    Icc (j-k) (j+k) ⊆ box n := by
  intro i hi
  rw [box, mem_Icc] at hj ⊢
  rw [mem_Icc] at hi
  omega

private theorem average_error (f : ℤ → ℝ) {y ε : ℝ} (hε : 0 ≤ ε) {k n : ℕ} (hk : k ≤ n)
    (hg : ∀ j, |f j - y| ≤ 2)
    (hi : ∀ j : ℤ, Icc (j-k) (j+k) ⊆ box n → |f j - y| ≤ ε) :
    |(∑ j ∈ box n, f j) / ((box n).card : ℝ) - y| ≤
      ε + 4 * k / ((box n).card : ℝ) := by
  have hs : box (n-k) ⊆ box n := by
    intro j hj
    rw [box, mem_Icc] at hj ⊢
    omega
  have hb : (box n \ box (n-k)).card = 2*k := by
    rw [card_sdiff_of_subset hs, card_box, card_box]
    omega
  have hc : ((box (n-k)).card : ℝ) ≤ (box n).card := by exact_mod_cast card_le_card hs
  have hn := card_box_pos n
  have he : (∑ j ∈ box n, f j) / ((box n).card : ℝ) - y =
      (∑ j ∈ box n, (f j - y)) / ((box n).card : ℝ) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn.ne']
  rw [he, abs_div, abs_of_pos hn, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_sdiff hs]
  have h₁ := sum_le_card_nsmul (box n \ box (n-k)) (fun j => |f j - y|) 2
    (fun j _ => hg j)
  have h₂ := sum_le_card_nsmul (box (n-k)) (fun j => |f j - y|) ε
    (fun j hj => hi j (interior hk hj))
  rw [nsmul_eq_mul, hb, Nat.cast_mul, Nat.cast_ofNat] at h₁
  rw [nsmul_eq_mul] at h₂
  linarith [mul_le_mul_of_nonneg_right hc hε]

/-- Average over the second site in a pair at a fixed separation. A pair
with its first site outside the volume contributes zero by definition. -/
def pairMean (Λ : Finset ℤ) (W : ℝ) (r : ℤ) (t : ℝ) : ℝ :=
  (∑ j ∈ Λ, ∫ ω, finiteCorr Λ W ω (j-r) j t ∂disorder) / (Λ.card : ℝ)

theorem pairMean_tendsto (W : ℝ) (r : ℤ) (t : ℝ) :
    Tendsto (fun n => pairMean (box n) W r t) atTop (𝓝 (spinProfile W r t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε / 2 := by positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (4 * Real.exp (8 * |t|))
  rw [mul_zero] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  filter_upwards [eventually_ge_atTop k,
    (card_box_tendsto.const_div_atTop (4 * k)).eventually (gt_mem_nhds hp)] with n hn hbd
  rw [Real.dist_eq, pairMean]
  refine (average_error _ hp.le hn ?_ ?_).trans_lt ?_
  · intro j
    have h₁ : |∫ ω, finiteCorr (box n) W ω (j-r) j t ∂disorder| ≤ 1 :=
      abs_integral_bound fun ω => finiteCorr_le_one _ W ω _ _ _
    exact (abs_sub _ _).trans ((add_le_add h₁ (spinProfile_le_one _ _ _)).trans (by norm_num))
  · intro j hj
    have h₁ := integral_finiteCorr_error W (j-r) j t k hj
    rw [sub_sub_cancel] at h₁
    exact h₁.trans hk.le
  · linarith

theorem pairMean_decay (n : ℕ) (W : ℝ) (r : ℤ) (t : ℝ) :
    |pairMean (box n) W r t| ≤ 4 * Real.exp (8 * |t|) * (1/2 : ℝ)^r.natAbs := by
  rw [pairMean, abs_div, abs_of_pos (card_box_pos n), div_le_iff₀ (card_box_pos n)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm _ ((box n).card : ℝ), ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun j _ => abs_integral_bound fun ω => ?_
  simpa only [sub_right_comm j r j, sub_self, zero_sub, Int.natAbs_neg] using
    finiteCorr_decay (box n) W ω (j-r) j t

end Locality

end Mbl.Heisenberg
