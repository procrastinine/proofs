import Kpz.ThermalTransport.ChangeState

/-!
# Comparing Gibbs states with a common boundary perturbation

Move one relative weight to the right of each expectation, leaving
the other at the left. This gives two connected correlations in the
free Gibbs state, with no commutation requirement on the tests.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [Nonempty α] (F H K : Matrix α α ℂ) (β : ℝ)
    (hF : Fᴴ = F) (hH : Hᴴ = H) (hK : Kᴴ = K)

include hF hH in
theorem right_weight (A : Matrix α α ℂ) :
    gibbs H β A = gibbs F β (A * (relative F H β)ᴴ) * gibbs H β (relative H F β) := by
  have h₀ := partition_ne_zero F β hF
  have h₁ := partition_ne_zero H β hH
  rw [normalizer,gibbs,gibbs,relative,Matrix.conjTranspose_mul,weight_conjTranspose _ _ hH,
    weight_conjTranspose _ _ hF,← Matrix.mul_assoc A,← Matrix.mul_assoc (weight F β),
    Matrix.trace_mul_comm _ (weight F (-β)),← Matrix.mul_assoc,weight_neg_mul,Matrix.one_mul,Matrix.trace_mul_comm A]
  field_simp

include hF hH in
theorem connected_weight (C A : Matrix α α ℂ) :
    connected H β C A =
      (connected F β C (A * (relative F H β)ᴴ) -
        connected F β C (relative F H β)ᴴ * gibbs H β A) *
          gibbs H β (relative H F β) := by
  have h₀ := right_weight F H β hF hH 1
  rw [gibbs_one _ _ hH,Matrix.one_mul] at h₀
  rw [connected,connected,connected,right_weight F H β hF hH (C*A),
    right_weight F H β hF hH C,Matrix.mul_assoc]
  have h₁ := right_weight F H β hF hH A
  linear_combination -gibbs F β C * h₁ +
    gibbs F β C * gibbs H β A * h₀

lemma joint_connected (hF : Fᴴ = F) (X Y : Matrix α α ℂ) :
    ‖connected F β X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  rw [connected,two_mul,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add
    ((norm_gibbs_le _ _ _ hF).trans (norm_mul_le _ _)) ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_gibbs_le _ _ _ hF) (norm_gibbs_le _ _ _ hF)
    (norm_nonneg _) (norm_nonneg _)


include hF in
lemma connected_replace (C E C₀ E₀ A : Matrix α α ℂ) {B B' D D' L : ℝ}
    (hc : ‖C₀‖ ≤ B) (hd : ‖E‖ ≤ D)
    (h₁ : ‖C - C₀‖ ≤ B') (h₂ : ‖E - E₀‖ ≤ D')
    (hl : ‖connected F β C₀ (A * E₀)‖ ≤ L * ‖A‖) :
    ‖connected F β C (A * E)‖ ≤ (2*B'*D + 2*B*D' + L) * ‖A‖ := by
  have e : connected F β C (A * E) = connected F β (C - C₀) (A * E) +
      connected F β C₀ (A * (E - E₀)) + connected F β C₀ (A * E₀) := by
    simp only [connected,mul_sub,sub_mul,gibbs_sub]
    ring
  rw [e,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hl)
  · rw [mul_right_comm _ D]
    exact (joint_connected F β hF _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left h₁ (by norm_num))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))) (norm_nonneg _)
        (mul_nonneg (by norm_num) ((norm_nonneg _).trans h₁)) |>.trans_eq (mul_assoc _ _ _).symm)
  · rw [mul_right_comm _ D']
    exact (joint_connected F β hF _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hc (by norm_num))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))) (norm_nonneg _)
        (mul_nonneg (by norm_num) ((norm_nonneg _).trans hc)) |>.trans_eq (mul_assoc _ _ _).symm)

include hF hH hK in
theorem compare_weight (A : Matrix α α ℂ) {L J M : ℝ}
    (hm : ‖relative H F β‖ ≤ M) (hj : ‖relative K H β‖ ≤ J)
    (ha : ‖connected F β (relative H K β) (A * (relative F H β)ᴴ)‖ ≤ L * ‖A‖)
    (h₁ : ‖connected F β (relative H K β) (relative F H β)ᴴ‖ ≤ L) :
    ‖gibbs K β A - gibbs H β A‖ ≤ 2 * L * ‖A‖ * M * J := by
  have hl := (norm_nonneg _).trans h₁
  rw [change _ _ _ _ hH hK,connected_weight _ _ _ hF hH,norm_mul,norm_mul,
    two_mul,add_mul]
  refine mul_le_mul (mul_le_mul ((norm_sub_le _ _).trans (add_le_add ha ?_))
    ((norm_gibbs_le _ _ _ hH).trans hm) (norm_nonneg _) (by positivity))
    ((norm_gibbs_le _ _ _ hK).trans hj) (norm_nonneg _)
      (mul_nonneg (by positivity) ((norm_nonneg _).trans hm))
  rw [norm_mul]
  exact mul_le_mul h₁ (norm_gibbs_le _ _ _ hH) (norm_nonneg _) hl

end Auxiliary
end Kpz.ThermalTransport
