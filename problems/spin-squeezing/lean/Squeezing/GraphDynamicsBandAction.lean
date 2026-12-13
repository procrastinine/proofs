module

public import Squeezing.GraphDynamicsBlocks

@[expose] public section

/-!
# A weighted action estimate from the individual block norms
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N k l : ℕ} {A : Op N} {w : ℕ → ℝ} {c : ℝ}

theorem entry_op (A : Op N) (k l : ℕ) (u v : Space N) :
    |entry A u v k l| ≤ ‖P N k u‖ * (‖P N k*A*P N l‖ * ‖P N l v‖) := by
  have he : entry A u v k l =
      (⟪P N k u,(P N k*A*P N l) (P N l v)⟫_ℂ).re := by
    rw [entry,mul_apply_eq_comp,mul_apply_eq_comp,P_id,←P_hermitian,P_id]
  rw [he]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((P N k*A*P N l).le_opNorm _) (norm_nonneg _)))

theorem weight_pairs (w : ℕ → ℝ) (u v : Space N) :
    (∑ p ∈ pairs N, ‖P N p.1 u‖ * (w p.2 * ‖P N p.2 v‖)) ≤
    5*‖u‖*‖weight N w v‖ := by
  let f := fun l => ‖P N l u‖
  let g := fun k => w k*‖P N k v‖
  have hf : ∑ l ∈ Finset.range (N+1), f l^2 = ‖u‖^2 := resolution u
  have hg : ∑ k ∈ Finset.range (N+1), g k^2 = ‖weight N w v‖^2 := by
    simp only [norm_weight,moment,g,mul_pow]
  have hh := (Finset.sum_mul_sq_le_sq_mul_sq (pairs N) (fun p => f p.1) (fun p => g p.2)).trans
    (mul_le_mul (pair_left f) (pair_right g) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by rw [hf]; positivity))
  rw [hf,hg] at hh
  apply le_of_sq_le_sq _ (by positivity)
  exact hh.trans_eq (by ring)

theorem band_action (hb : Band 2 A) (hc : 0 ≤ c)
    (h : ∀ k l, k ≤ l+2 → l ≤ k+2 → ‖P N k*A*P N l‖ ≤ c*w l) (v : Space N) :
    ‖A v‖ ≤ 5*c*‖weight N w v‖ := by
  have he : (∑ p ∈ pairs N, entry A (A v) v p.1 p.2) = ‖A v‖^2 := by
    rw [sum_pairs,sum_entry,Ward.norm_square]
    intro l k hl
    have hx : P N l (A (P N k v)) = 0 := DFunLike.congr_fun (hb hl) v
    simp only [entry,P_hermitian,hx,inner_zero_right,Complex.zero_re]
  have ht : ‖A v‖^2 ≤ c*(5*‖A v‖*‖weight N w v‖) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (weight_pairs w (A v) v) hc)
    rw [←he,Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => (le_abs_self _).trans ((entry_op _ _ _ _ _).trans ?_)
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hp
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (h _ _ h₁ h₂) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
  by_cases hz : A v = 0
  · rw [hz,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  linarith only [ht]

end Squeezing.GraphDynamics
